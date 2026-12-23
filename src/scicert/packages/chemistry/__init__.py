"""Exact atom and electric-charge inventories for a registered chemical equation."""
from collections import Counter
from collections.abc import Mapping
from fractions import Fraction
import re

from scicert.core.budget import Budget
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.packages.evidence import original_document
from scicert.numerics.rational import format_q, rational

from scicert.packages.answer_outputs import Category

NAME = "chemistry"
VERSION = "1.0"

ANSWER_OUTPUTS = {"reaction_balance": {"balance": Category("decision")}}
CONSTRUCTORS = {"reaction_balance": ("species_digest", "reaction_digest", "reaction_id")}
INFERENCE = set()
VALIDATION = {"reaction_balance"}

REQUEST = "scicert-chemistry-reaction-balance-request/1"
CATALOG = "scicert-chemistry-species/1"
EQUATION = "scicert-chemistry-equation/1"
ELEMENTS = frozenset("""
H He Li Be B C N O F Ne Na Mg Al Si P S Cl Ar K Ca Sc Ti V Cr Mn Fe Co Ni Cu Zn
Ga Ge As Se Br Kr Rb Sr Y Zr Nb Mo Tc Ru Rh Pd Ag Cd In Sn Sb Te I Xe Cs Ba La Ce
Pr Nd Pm Sm Eu Gd Tb Dy Ho Er Tm Yb Lu Hf Ta W Re Os Ir Pt Au Hg Tl Pb Bi Po At Rn
Fr Ra Ac Th Pa U Np Pu Am Cm Bk Cf Es Fm Md No Lr Rf Db Sg Bh Hs Mt Ds Rg Cn Nh Fl
Mc Lv Ts Og
""".split())
SYMBOL = re.compile(r"[A-Z][a-z]?")
DIGITS = re.compile(r"[0-9]+")


def _label(value):
    return type(value) is str and value and value == value.strip()


def check_arguments(profile, value):
    require(type(profile) is str and profile in CONSTRUCTORS and isinstance(value, Mapping),
            "CHEMISTRY_ARGUMENTS")
    fields = set(CONSTRUCTORS[profile])
    require(set(value) == fields or (set(value) == fields | {"format"} and
            value["format"] == "scicert-language-reaction-balance/1"), "CHEMISTRY_ARGUMENTS")
    for key in ("species_digest", "reaction_digest"):
        require(type(value[key]) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value[key]),
                "CHEMISTRY_DIGEST")
    require(_label(value["reaction_id"]), "CHEMISTRY_REACTION_ID")


def _multiplier(text, pos, budget):
    digits = DIGITS.match(text, pos)
    if digits is None:
        return 1, pos
    spelling = digits.group()
    require(spelling[0] != "0", "CHEMISTRY_FORMULA_COUNT")
    # Bound conversion before handing a potentially large numeral to int().
    require(len(spelling) <= budget.limits.input_integer_bits * 30103 // 100000 + 1, "INTEGER_LIMIT")
    number = int(spelling)
    require(number.bit_length() <= budget.limits.input_integer_bits, "INTEGER_LIMIT")
    return number, digits.end()


def _add_atoms(total, component, count, budget):
    for symbol, atoms in component.items():
        budget.tick()
        total[symbol] = budget.fraction(total[symbol] + budget.fraction(count * atoms))


def _formula(text, charge, budget):
    """Parse case-sensitive symbols, nested parentheses and dot-separated adducts."""
    require(type(text) is str and text, "CHEMISTRY_FORMULA")
    if text == "e-":
        require(charge == -1, "CHEMISTRY_ELECTRON_CHARGE")
        return {}
    total = Counter()
    # A leading number is allowed only after an adduct separator. Isotope
    # prefixes such as 13C must not silently become thirteen carbon atoms.
    for index, part in enumerate(text.split(".")):
        require(part, "CHEMISTRY_FORMULA")
        factor, pos = _multiplier(part, 0, budget) if index else (1, 0)
        stack = [Counter()]
        while pos < len(part):
            budget.tick()
            ch = part[pos]
            if ch == "(":
                require(len(stack) < budget.limits.depth, "DEPTH_LIMIT")
                stack.append(Counter())
                pos += 1
            elif ch == ")":
                require(len(stack) > 1 and stack[-1], "CHEMISTRY_FORMULA_GROUP")
                atoms = stack.pop()
                multiplicity, pos = _multiplier(part, pos + 1, budget)
                _add_atoms(stack[-1], atoms, multiplicity, budget)
            else:
                match = SYMBOL.match(part, pos)
                require(match is not None and match.group() in ELEMENTS, "CHEMISTRY_ELEMENT")
                multiplicity, pos = _multiplier(part, match.end(), budget)
                _add_atoms(stack[-1], {match.group(): 1}, multiplicity, budget)
        require(len(stack) == 1 and stack[0], "CHEMISTRY_FORMULA_GROUP")
        _add_atoms(total, stack[0], factor, budget)
    return dict(total)


def _species(catalog, budget):
    require(type(catalog["species"]) is list and catalog["species"], "CHEMISTRY_SPECIES")
    entries = {}
    for row in catalog["species"]:
        require(type(row) is dict and set(row) == {"id","formula","charge"}
                and _label(row["id"]) and type(row["charge"]) is int, "CHEMISTRY_SPECIES")
        name = row["id"]
        require(name not in entries, "CHEMISTRY_DUPLICATE_SPECIES")
        entries[name] = (_formula(row["formula"], row["charge"], budget), row["charge"])
    return entries


def _inventory(rows, species, budget):
    require(type(rows) is list and rows, "CHEMISTRY_EQUATION_SIDE")
    elements = Counter()
    total_charge = Fraction(0)
    seen = set()
    for row in rows:
        require(type(row) is dict and set(row) == {"species", "coefficient"} and _label(row["species"]),
                "CHEMISTRY_EQUATION_TERM")
        name = row["species"]
        require(name in species and name not in seen, "CHEMISTRY_EQUATION_SPECIES")
        seen.add(name)
        count = rational(row["coefficient"])
        require(count > 0, "CHEMISTRY_COEFFICIENT")
        atoms, charge = species[name]
        _add_atoms(elements, atoms, count, budget)
        total_charge = budget.fraction(total_charge + budget.fraction(count * charge))
    return elements, total_charge


def verify(profile, value, store, request_bytes):
    """Recompute both inventories from the supplied species and equation originals."""
    check_arguments(profile, value)
    require(type(request_bytes) is bytes, "SCIENTIFIC_INDEPENDENT_REQUEST_REQUIRED")
    target = {key: value[key] for key in CONSTRUCTORS[profile]}
    require(decode(request_bytes) == {"format": REQUEST, **target}, "CHEMISTRY_REQUEST_TARGET")
    catalog = original_document(
        store, value["species_digest"], format_id=CATALOG, fields=("species",),
        original_error="CHEMISTRY_ORIGINAL_REQUIRED", schema_error="CHEMISTRY_ORIGINAL_FIELDS",
    )
    equation = original_document(
        store, value["reaction_digest"], format_id=EQUATION,
        fields=("reaction_id", "species_digest", "reactants", "products"),
        original_error="CHEMISTRY_ORIGINAL_REQUIRED", schema_error="CHEMISTRY_ORIGINAL_FIELDS",
    )
    require(equation["reaction_id"] == value["reaction_id"] and equation["species_digest"] == value["species_digest"],
            "CHEMISTRY_EQUATION_TARGET")
    budget = Budget()
    species = _species(catalog, budget)
    left, left_charge = _inventory(equation["reactants"], species, budget)
    right, right_charge = _inventory(equation["products"], species, budget)
    elements = sorted(left.keys() | right.keys())
    residual = {name: budget.fraction(right[name] - left[name]) for name in elements}
    charge_residual = budget.fraction(right_charge - left_charge)
    atom_balance = all(q == 0 for q in residual.values())
    charge_balance = charge_residual == 0

    def wire(q):
        try:
            text = format_q(q)
        except ValueError as error:
            raise VerificationError("RATIONAL_LIMIT", "Inventory exceeds decimal encoding capacity") from error
        require(len(text) <= budget.limits.string_chars, "STRING_LIMIT")
        return text

    def side(inventory, charge):
        return {"atoms_by_element": {k: wire(inventory[k]) for k in elements},
                "elementary_charge": wire(charge)}

    result = {
        "format": "scicert-chemistry-reaction-balance-result/1", "reaction_id": value["reaction_id"],
        "species_digest": value["species_digest"], "reaction_digest": value["reaction_digest"],
        "decision": "BALANCED" if atom_balance and charge_balance else "UNBALANCED",
        "atoms_conserved": atom_balance, "charge_conserved": charge_balance,
        "reactants": side(left, left_charge), "products": side(right, right_charge),
        "products_minus_reactants": side(residual, charge_residual),
        "scope": "element counts and elementary charge per written reaction extent for the registered species",
        "isotopic_balance_established": False, "reaction_feasibility_established": False,
        "empirical_qualification_established": False, "kernel_checked": False,
    }
    return {"status": "OPEN", "request_sha256": raw_digest(request_bytes), profile: result}
