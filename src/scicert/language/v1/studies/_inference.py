"""Common input checks for exact finite-sample inference."""

import re

from scicert.core.errors import VerificationError
from scicert.numerics.rational import rational


def require(condition, name):
    if not condition:
        raise ValueError(f"Invalid {name}")


def fields(record, names, label):
    require(type(record) is dict and record.keys() == set(names.split()), label)


def positive(value, maximum, name):
    require(type(value) is int and 1 <= value <= maximum, name)
    return value


def identifier(value):
    require(type(value) is str and re.fullmatch(r"[A-Za-z0-9_-]{1,64}", value), "identifier")
    return value


def exact(value, label):
    try:
        return rational(value, max_bits=64)
    except VerificationError as error:
        raise ValueError(f"Invalid {label}") from error


def protocol(inputs, claims, properties):
    plan = {"claims": claims, "use": "synthetic-method-check", "scope": "conditional"}
    require(inputs["assurance_plan"] == plan, "assurance plan")
    selected = inputs["protocol"]
    fields(selected, "intended_use risk_budget " + properties, "protocol fields")
    require(selected["intended_use"] == plan["use"], "intended use")
    alpha = exact(selected["risk_budget"], "risk budget")
    require(0 < alpha < 1, "risk budget")
    return selected, alpha
