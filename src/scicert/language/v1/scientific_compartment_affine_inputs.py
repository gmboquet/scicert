"""Canonical affine relations on one independently released compartment slab."""

from copy import deepcopy

from scicert.campaign.scientific_provenance import is_pin
from scicert.core.errors import require
from scicert.core.types import unit_type
from scicert.numerics.rational import rational


FORMAT = "compartment_slab_affine_inputs/1"
CODE = "SCI_RSI_COMPARTMENT_AFFINE_INPUTS"
_RATE_UNIT = (0, 0, -1, 0, 0, 0, 0)
_FIELDS = {"amount", "rate", "auxiliary"}


def _name(value):
    return type(value) is str and bool(value) and value.isprintable() and value.strip() == value


def _band(value):
    require(type(value) is list and len(value) == 2, CODE)
    lower, upper = map(rational, value)
    require(0 <= lower <= upper, CODE)


def slab_affine_statement(statement):
    """Copy the exact canonical release before an independent review is made."""
    require(type(statement) is dict and statement.keys() == {"format", "warrant", "auxiliary", "inequalities"}
            and statement["format"] == FORMAT and is_pin(statement["warrant"])
            and type(statement["auxiliary"]) is list and type(statement["inequalities"]) is list
            and bool(statement["inequalities"]), CODE)
    auxiliary = []
    for row in statement["auxiliary"]:
        require(type(row) is dict and row.keys() == {"name", "kind", "bounds_si"}
                and _name(row["name"]) and row["kind"] in ("amount", "rate"), CODE)
        _band(row["bounds_si"])
        auxiliary.append(row["name"])
    require(auxiliary == sorted(set(auxiliary)), CODE)
    row_ids = []
    for row in statement["inequalities"]:
        require(type(row) is dict and row.keys() == {"id", "terms", "unit", "upper_si"} and _name(row["id"])
                and type(row["terms"]) is list and bool(row["terms"]), CODE)
        unit_type(row["unit"])
        rational(row["upper_si"])
        keys = []
        for term in row["terms"]:
            require(type(term) is dict and term.keys() == {"kind", "name", "coefficient_si", "coefficient_unit"}
                    and type(term["kind"]) is str and term["kind"] in _FIELDS and _name(term["name"]), CODE)
            require(rational(term["coefficient_si"]) != 0, CODE)
            unit_type(term["coefficient_unit"])
            keys.append((term["kind"], term["name"]))
        require(keys == sorted(set(keys)), CODE)
        row_ids.append(row["id"])
    require(row_ids == sorted(set(row_ids)), CODE)
    return deepcopy(statement)


def check_field_roster(statement, *, amount_names, rate_names, stock_unit):
    """Check authorized fields and exact SI coefficient dimensions."""
    stock = unit_type(stock_unit)
    units = {("amount", name): stock for name in amount_names}
    units.update({("rate", name): _RATE_UNIT for name in rate_names})
    units.update({("auxiliary", row["name"]): stock if row["kind"] == "amount" else _RATE_UNIT
                  for row in statement["auxiliary"]})
    for row in statement["inequalities"]:
        output = unit_type(row["unit"])
        for term in row["terms"]:
            operand = units.get((term["kind"], term["name"]))
            require(operand is not None and tuple(a + b for a, b in zip(
                operand, unit_type(term["coefficient_unit"]), strict=True)) == output, CODE + "_UNITS")
