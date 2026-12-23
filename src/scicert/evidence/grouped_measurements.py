"""Conditional inference for equally weighted means of independent bounded clusters.

For fixed clusters with arbitrary internal dependence, let M_i be the within-cluster
arithmetic mean. Under independence of the M_i and support [L,U] almost surely,
Hoeffding gives P(|mean(M_i) - mean(E[M_i])| >= r) <= 2 exp(-2 k r²/(U-L)²).
Cluster expectations can differ. This host bridge uses an exact positive Taylor lower
bound for the exponential, also used by the bounded-IID profile. It does not apply
that profile's common-expectation theorem to a heterogeneous family.
"""
from collections import Counter
import csv
from fractions import Fraction
import io
import re

from scicert.core.budget import Budget, Limits
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require, VerificationError
from scicert.numerics.exp_witness import exp_lower
from scicert.numerics.rational import format_q, rational


PROTOCOL = "scicert-grouped-measurements-protocol/1"
REQUEST = "scicert-equal-cluster-mean-request/1"
TARGET = "mean-of-cluster-expectations/equal-cluster-weights/v1"
LIMITS = Limits(bytes=256_000, nodes=16_000, depth=8, string_chars=500, arithmetic_bits=4096, steps=150_000)
MAX_GROUPS, MAX_ROWS, MAX_TABLE_BYTES = 512, 20_000, 2_000_000
_DECIMAL = re.compile(r"-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?\Z", re.ASCII)
ASSUMPTIONS = (
    "The partition, roster, inclusion rule, support, radius and risk are fixed independently of measurement outcomes.",
    "Cluster means are independent measurable random variables on one probability space; dependence within each cluster is unrestricted.",
    "Each included measured variable belongs to the declared support almost surely in repeated sampling.",
    "The measurement and aggregation procedure on repeated samples targets the same reported observable.",
)


def _fields(obj, names, code):
    require(type(obj) is dict and set(obj) == set(names), code)


def _name(text):
    return type(text) is str and bool(text) and text == text.strip() and len(text) <= 128


def _protocol(raw):
    p = decode(raw, LIMITS)
    _fields(p, ("format", "series", "unit", "group_column", "row_key_columns", "value_column",
                "clusters", "excluded_clusters", "degree"), "GROUPED_PROTOCOL")
    require(p["format"] == PROTOCOL and all(_name(p[k]) for k in ("series", "unit", "group_column", "value_column")),
            "GROUPED_PROTOCOL")
    keys = p["row_key_columns"]
    require(type(keys) is list and 1 <= len(keys) <= 4 and all(_name(k) for k in keys)
            and len(keys) == len(set(keys)) and p["value_column"] not in keys
            and p["group_column"] != p["value_column"], "GROUPED_ROW_KEYS")
    groups, excluded = p["clusters"], p["excluded_clusters"]
    require(type(groups) is dict and 1 <= len(groups) <= MAX_GROUPS and type(excluded) is dict
            and len(groups) + len(excluded) <= MAX_GROUPS and not set(groups) & set(excluded), "GROUPED_CLUSTER_INVENTORY")
    for group, record in groups.items():
        require(_name(group), "GROUPED_CLUSTER_ID")
        _fields(record, ("rows", "weight"), "GROUPED_CLUSTER_INVENTORY")
        require(type(record["rows"]) is int and 1 <= record["rows"] <= MAX_ROWS, "GROUPED_ROW_COUNT")
        require(rational(record["weight"], 64) == Fraction(1, len(groups)), "GROUPED_WEIGHT")
    for group, record in excluded.items():
        require(_name(group), "GROUPED_CLUSTER_ID")
        _fields(record, ("rows", "reason"), "GROUPED_EXCLUSION")
        require(type(record["rows"]) is int and 1 <= record["rows"] <= MAX_ROWS and _name(record["reason"]),
                "GROUPED_EXCLUSION")
    require(sum(r["rows"] for r in (*groups.values(), *excluded.values())) <= MAX_ROWS, "GROUPED_ROW_COUNT")
    require(type(p["degree"]) is int and 0 <= p["degree"] <= 32, "GROUPED_TAIL_DEGREE")
    return p


def _measure(table, p, lower, upper, budget):
    require(type(table) is bytes and len(table) <= MAX_TABLE_BYTES, "GROUPED_TABLE")
    try:
        reader = csv.DictReader(io.StringIO(table.decode("utf-8"), newline=""), strict=True)
        columns = reader.fieldnames
        required = {p["group_column"], p["value_column"], *p["row_key_columns"]}
        require(columns and len(columns) <= 64 and all(_name(c) for c in columns)
                and len(columns) == len(set(columns)) and required <= set(columns), "GROUPED_TABLE_COLUMNS")
        groups, excluded = p["clusters"], p["excluded_clusters"]
        identities, counts = set(), Counter()
        sums = dict.fromkeys(groups, Fraction(0))
        for row in reader:
            budget.tick()
            require(len(identities) < MAX_ROWS and None not in row and None not in row.values(), "GROUPED_TABLE_ROW")
            group = row[p["group_column"]]
            identity = tuple(row[k] for k in p["row_key_columns"])
            require(all(_name(part) for part in identity), "GROUPED_ROW_KEY")
            require(identity not in identities, "GROUPED_DUPLICATE_OBSERVATION")
            identities.add(identity)
            require(group in groups or group in excluded, "GROUPED_UNKNOWN_CLUSTER")
            counts[group] += 1
            if group in groups:
                cell = row[p["value_column"]]
                require(len(cell) <= 40 and _DECIMAL.fullmatch(cell), "GROUPED_MEASUREMENT")
                measured = Fraction(cell)
                require(lower <= measured <= upper, "GROUPED_SUPPORT")
                sums[group] = budget.fraction(sums[group] + measured)
    except (UnicodeError, csv.Error) as err:
        raise VerificationError("GROUPED_TABLE", "Expected bounded UTF-8 CSV records") from err
    expected = {key: value["rows"] for key, value in (groups | excluded).items()}
    require(dict(counts) == expected, "GROUPED_OBSERVED_GROUP_COUNTS")
    return {key: budget.fraction(total / counts[key]) for key, total in sorted(sums.items())}, counts


def evaluate(value, attachments, request):
    """Reconstruct every declared cluster; certificate reports conditional arithmetic only."""
    require(type(request) is bytes, "SCIENTIFIC_VERIFICATION_REQUEST")
    protocol = attachments.get(value["protocol_digest"])
    table = attachments.get(value["measurements_digest"])
    require(type(protocol) is bytes and raw_digest(protocol) == value["protocol_digest"], "GROUPED_PROTOCOL_BINDING")
    require(type(table) is bytes and len(table) <= MAX_TABLE_BYTES and raw_digest(table) == value["measurements_digest"],
            "GROUPED_TABLE_BINDING")
    p = _protocol(protocol)
    req = decode(request, LIMITS)
    _fields(req, ("format", "protocol_digest", "measurements_digest", "target", "unit", "cluster_count",
                  "support", "radius", "risk"), "GROUPED_REQUEST")
    count = len(p["clusters"])
    require(req["format"] == REQUEST and req["target"] == TARGET and req["unit"] == p["unit"]
            and req["protocol_digest"] == value["protocol_digest"] and req["measurements_digest"] == value["measurements_digest"],
            "GROUPED_REQUEST_BINDING")
    require(type(req["cluster_count"]) is int and req["cluster_count"] == count, "GROUPED_REQUESTED_CLUSTER_COUNT")
    support = req["support"]
    require(type(support) is list and len(support) == 2, "GROUPED_SUPPORT")
    lower, upper = (rational(x, 128) for x in support)
    radius, risk = rational(req["radius"], 128), rational(req["risk"], 128)
    require(lower < upper and radius > 0 and 0 < risk < 1, "GROUPED_TAIL_PARAMETERS")
    budget = Budget(LIMITS)
    means, counts = _measure(table, p, lower, upper, budget)
    center = budget.fraction(sum(means.values(), Fraction(0)) / count)
    exponent = budget.fraction(2 * count * radius**2 / (upper - lower)**2)
    polynomial = exp_lower(exponent, p["degree"], 2/risk, budget)
    return {"status": "OPEN", "grouped_mean": {
        "format": "scicert-equal-cluster-mean-witness/1", "protocol_digest": value["protocol_digest"],
        "measurements_digest": value["measurements_digest"], "request_sha256": raw_digest(request),
        "series": p["series"], "unit": p["unit"], "target": TARGET, "support": support,
        "source_rows": sum(counts.values()), "used_measurement_rows": sum(counts[g] for g in means),
        "independent_unit_count_assumed": count, "excluded_clusters": p["excluded_clusters"],
        "clusters": [{"id": g, "used_rows": counts[g], "within_cluster_row_weight": format_q(Fraction(1, counts[g])),
                      "cluster_weight": p["clusters"][g]["weight"], "observed_cluster_mean": format_q(m)}
                     for g, m in means.items()],
        "estimate": format_q(center), "radius": req["radius"], "risk": req["risk"],
        "interval_intersected_with_support": [format_q(max(lower, center-radius)), format_q(min(upper, center+radius))],
        "method": "two-sided Hoeffding bound for independent bounded cluster means",
        "exponent": format_q(exponent), "exp_lower": format_q(polynomial), "degree": p["degree"],
        "tail_upper_bound": format_q(2/polynomial), "conditional_tail_arithmetic_checked": True,
        "assumptions": list(ASSUMPTIONS), "arbitrary_dependence_within_cluster_allowed": True,
        "common_expectation_required": False, "independence_established": False,
        "support_almost_surely_established": False, "prior_registration_established": False,
        "actual_study_coverage_established": False, "kernel_checked": False, "rsi_eligibility_established": False,
    }}
