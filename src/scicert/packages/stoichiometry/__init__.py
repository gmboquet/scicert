"""Mass of an elemental constituent in a measured sample of one neutral compound."""
from collections.abc import Mapping
from fractions import Fraction
import re

from scicert.core.budget import Budget
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.rational import format_q, interval
from scicert.packages.answer_outputs import Enclosure
from scicert.packages.chemistry import CATALOG, _species
from scicert.packages.evidence import original_document
from scicert.language.v1.quantity_kinds import single, to_wire
from scicert.language.v1.types import unit_info

NAME = "stoichiometry"
VERSION = "1.0"
OPERATOR = "element_mass"
PINS = ("species_digest", "molar_masses_digest", "sample_digest")
CONSTRUCTORS = {OPERATOR: (*PINS, "compound", "element_species")}
INFERENCE = {OPERATOR}
VALIDATION = set()
ANSWER_OUTPUTS = {OPERATOR: {"mass": Enclosure("element_mass_kg", unit="kg", kinds_field="mass_kinds",
                                               kind_arguments=("species_digest","element_species"))}}
REQUEST = "scicert-element-mass-request/1"
MASSES = "scicert-element-molar-masses/1"
SAMPLE = "scicert-compound-mass/1"


def check_arguments(profile, value):
    require(profile == OPERATOR and isinstance(value, Mapping) and set(value)-{"format"} == set(CONSTRUCTORS[profile])
            and ("format" not in value or value["format"] == "scicert-language-element-mass/1"), "ELEMENT_MASS_ARGUMENTS")
    require(all(type(value[k]) is str and re.fullmatch(r"sha256:[0-9a-f]{64}",value[k]) for k in PINS)
            and all(type(value[k]) is str and value[k] and value[k].strip() == value[k] for k in ("compound","element_species")),
            "ELEMENT_MASS_TARGET")


def verify(profile, value, store, request_bytes):
    check_arguments(profile,value)
    target = {k:value[k] for k in CONSTRUCTORS[profile]}
    require(type(request_bytes) is bytes and decode(request_bytes) == {"format":REQUEST, **target}, "ELEMENT_MASS_REQUEST")

    def read(key, fmt, fields):
        return original_document(store,value[key],format_id=fmt,fields=fields,
                                 original_error="ELEMENT_MASS_ORIGINAL",schema_error="ELEMENT_MASS_FIELDS")

    catalog = read("species_digest",CATALOG,("species",))
    masses = read("molar_masses_digest",MASSES,("species_digest","compound","unit","elements"))
    sample = read("sample_digest",SAMPLE,("species_digest","compound","unit","mass"))
    require(all(doc["species_digest"] == target["species_digest"] and doc["compound"] == target["compound"]
                for doc in (sample,masses)), "ELEMENT_MASS_SAMPLE_TARGET")
    budget = Budget()
    species = _species(catalog,budget)
    require(all(target[key] in species for key in ("compound","element_species")), "ELEMENT_MASS_SPECIES")
    atoms, charge = species[target["compound"]]
    constituent, element_charge = species[target["element_species"]]
    require(charge == element_charge == 0 and atoms and len(constituent) == 1 and next(iter(constituent.values())) == 1,
            "ELEMENT_MASS_NEUTRAL_FORMULA")
    symbol = next(iter(constituent))
    require(masses["unit"] in ("g/mol","kg/mol") and type(masses["elements"]) is dict
            and masses["elements"].keys() == atoms.keys(), "ELEMENT_MASS_MOLAR_TABLE")
    own_low = own_high = other_low = other_high = Fraction(0)
    for element, count in atoms.items():
        low, high = interval(masses["elements"][element])
        require(low > 0, "ELEMENT_MASS_MOLAR_RANGE")
        low, high = budget.fraction(low*count), budget.fraction(high*count)
        if element == symbol:
            own_low, own_high = low, high
        else:
            other_low, other_high = budget.fraction(other_low+low), budget.fraction(other_high+high)
    # The same elemental molar mass occurs in the numerator and denominator.
    fraction_low = budget.fraction(own_low / (own_low+other_high))
    fraction_high = budget.fraction(own_high / (own_high+other_low))
    require(type(sample["unit"]) is str, "ELEMENT_MASS_UNIT")
    dimension, scale = unit_info(sample["unit"])
    require(dimension == unit_info("kg")[0], "ELEMENT_MASS_UNIT")
    low, high = interval(sample["mass"])
    require(low >= 0, "ELEMENT_MASS_NONNEGATIVE")
    mass_low, mass_high = budget.fraction(low*scale*fraction_low), budget.fraction(high*scale*fraction_high)
    require(all(max(abs(q.numerator).bit_length(),q.denominator.bit_length()) <= 4096
                for q in (mass_low,mass_high,fraction_low,fraction_high)), "RATIONAL_LIMIT")
    result = {"format":"scicert-element-mass-result/1", **target, "element":symbol,
              "mass_fraction":{"lower":format_q(fraction_low),"upper":format_q(fraction_high)},
              "element_mass_kg":{"lower":format_q(mass_low),"upper":format_q(mass_high)},
              "mass_kinds":to_wire(single(target["species_digest"],target["element_species"])),
              "scope":"elemental inventory conditional on a pure neutral compound, its registered formula, sample mass and elemental molar-mass bounds",
              "sample_purity_established":False, "isotopic_composition_established":False,
              "empirical_qualification_established":False, "kernel_checked":False}
    return {"status":"OPEN", "request_sha256":raw_digest(request_bytes), profile:result}
