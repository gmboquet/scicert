"""Outer sampled first-attainment labels on one conservative compartment LP."""

from dataclasses import dataclass
from fractions import Fraction as Q

from ..core.budget import Budget, Limits
from ..core.codec import digest
from ..core.errors import RESOURCE_CODES, VerificationError, require
from . import affine_feasibility, affine_projection, conservative_compartment_relaxation as compartments
from .compartment_proof import sparse_vector, wire_rational as _q
from .rational import format_q

FORMAT = "scicert-compartment-first-sample-outer-set/1"
COMPLETE = "CONDITIONAL_COMPARTMENT_FIRST_SAMPLE_OUTER_SET"
OPEN = "OPEN_COMPARTMENT_FIRST_SAMPLE"
POSSIBLE = "POSSIBLE_IN_RELAXATION"
INFEASIBLE = "EXCLUDED_AFFINE_INFEASIBLE"
NO_STRICT_MARGIN = "EXCLUDED_NO_STRICT_MARGIN"
ZERO = Q(0)
ONE = Q(1)
_OPEN_LP_CODES = RESOURCE_CODES | {"RATIONAL_LIMIT", "AFFINE_PROJECTION_NO_FINITE_OPTIMUM"}


@dataclass(frozen=True)
class Sample:
    """A UTC-second label and an adopted affine readout ID in the same observable unit."""

    label: int
    readout: str | None


def _pin(value):
    return (type(value) is str and len(value) == 71 and value.startswith("sha256:")
            and all(ch in "0123456789abcdef" for ch in value[7:]))


def _request(rollout, samples, band, continuous):
    require(type(samples) in (list, tuple) and 1 <= len(samples) <= 64
            and all(type(s) is Sample and type(s.label) is int and 0 <= s.label < 2**63
                    and (s.readout is None or type(s.readout) is str and 0 < len(s.readout) <= 160
                         and s.readout.isascii() and s.readout.isprintable() and s.readout.strip() == s.readout)
                    for s in samples)
            and all(a.label < b.label for a, b in zip(samples, samples[1:])), "COMPARTMENT_SAMPLE_ROSTER")
    require(band is None or type(band) in (list, tuple) and len(band) == 2
            and all(type(q) is Q and max(abs(q.numerator).bit_length(), q.denominator.bit_length())
                    <= Limits().input_integer_bits for q in band)
            and band[0] <= band[1], "COMPARTMENT_THRESHOLD_BAND")
    if rollout is not None:
        require(type(rollout) is dict and rollout.get("format") == compartments.FORMAT
                and _pin(rollout.get("identity")), "COMPARTMENT_SAMPLE_ROLLOUT")
        support, covered = rollout.get("support"), rollout.get("covered_until")
        require(type(support) is list and len(support) == 2
                and all(type(t) is int for t in [*support, covered])
                and 0 <= support[0] <= covered <= support[1] < 2**63,
                "COMPARTMENT_SAMPLE_COVERAGE")
        coverage = {"support_s": list(support), "covered_until_s": covered}
    else:
        coverage = None
    result = {"format": FORMAT, "rollout": None if rollout is None else rollout["identity"], "coverage": coverage,
            "samples": [{"label_s": s.label, "readout": s.readout} for s in samples],
            "threshold_band": None if band is None else [format_q(q) for q in band]}
    if continuous is not None:
        from .compartment_continuous_error import FORMAT as CONTINUOUS

        require(type(continuous) is dict and continuous.get("format") == CONTINUOUS
                and _pin(continuous.get("identity")) and rollout is not None
                and continuous.get("rollout") == rollout["identity"]
                and continuous["identity"] == digest({k: v for k, v in continuous.items() if k != "identity"}),
                "COMPARTMENT_SAMPLE_CONTINUOUS_SCOPE")
        result["continuous_comparison"] = continuous["identity"]
    return result


def _unwire(entries, size, budget):
    return sparse_vector(entries, size, budget, code="COMPARTMENT_SAMPLE_SPARSE")


def _wire(vector):
    return [[i, format_q(q)] for i, q in enumerate(vector) if q]


def _source(rollout, samples, band, budget, continuous):
    if band is None:
        return None, "MISSING_THRESHOLD"
    if rollout is None:
        return None, "MISSING_ROLLOUT"
    require(rollout["identity"] == digest({k: v for k, v in rollout.items() if k != "identity"}),
            "COMPARTMENT_SAMPLE_ROLLOUT_IDENTITY")
    if rollout.get("status") != compartments.COMPLETE or rollout["covered_until"] != rollout["support"][1]:
        return None, "INCOMPLETE_ROLLOUT"
    readouts = rollout.get("readouts")
    require(type(readouts) is dict, "COMPARTMENT_SAMPLE_READOUT_SUPPORT")
    if any(s.readout is None or s.readout not in readouts or
           not rollout["support"][0] <= s.label <= rollout["covered_until"] for s in samples):
        return None, "MISSING_SAMPLE_READOUT_OR_COVERAGE"
    budget.fraction(band[0])
    budget.fraction(band[1])
    proof, slabs = rollout.get("proof_system"), rollout.get("slabs")
    require(type(proof) is dict and type(proof.get("columns")) is list and type(proof.get("inequalities")) is list
            and type(slabs) is list, "COMPARTMENT_SAMPLE_PROOF_SYSTEM")
    columns, original = proof["columns"], proof["inequalities"]
    dim = len(columns)
    # Threshold and margin add two columns. Reserve the query rows and objective before expansion.
    require((len(original) + len(samples) + 5) * (2 * (dim + 2) + 1) <= budget.limits.nodes,
            "RESOURCE_LIMIT", "Compartment first-sample affine dictionary size")
    base = []
    for row in original:
        require(type(row) is dict and {"terms", "upper"} <= row.keys(), "COMPARTMENT_SAMPLE_PROOF_SYSTEM")
        base.append((_unwire(row["terms"], dim, budget), _q(row["upper"], budget)))

    if continuous is not None and continuous.get("status") != "CONDITIONAL_CONTINUOUS_LAW_COMPARISON":
        return None, "OPEN_CONTINUOUS_COMPARISON"
    forms, supports = [], []
    for sample in samples:
        item = readouts[sample.readout]
        require(type(item) is dict and (item.get("columns"), item.get("rows")) == (dim, len(base))
                and {"objective", "offset"} <= item.keys(), "COMPARTMENT_SAMPLE_READOUT_PREFIX")
        form = _unwire(item["objective"], dim, budget)
        dependencies = set()
        for i, weight in enumerate(form):
            if weight:
                column = columns[i]
                require(type(column) is dict and column.get("kind") == "transfer_rate"
                        and type(column.get("slab")) is int and 0 <= column["slab"] < len(slabs),
                        "COMPARTMENT_SAMPLE_READOUT_SUPPORT")
                dependencies.add(column["slab"])
        allowance = ZERO
        if continuous is not None:
            readout = continuous["readouts"].get(sample.readout)
            if readout is None:
                return None, "MISSING_CONTINUOUS_READOUT"
            require(type(readout) is dict and type(readout.get("support")) is list and len(readout["support"]) == 2
                    and readout["support"][1] == sample.label, "COMPARTMENT_SAMPLE_CONTINUOUS_SCOPE")
            allowance = _q(readout["numerical_radius"], budget)
            require(allowance >= 0, "COMPARTMENT_SAMPLE_CONTINUOUS_ALLOWANCE")
        forms.append((form, _q(item["offset"], budget), allowance))
        used_slabs = []
        for i in sorted(dependencies):
            slab = slabs[i]
            support = slab.get("support") if type(slab) is dict else None
            require(type(support) is list and len(support) == 2 and all(type(t) is int for t in support)
                    and rollout["support"][0] <= support[0] < support[1] <= rollout["covered_until"],
                    "COMPARTMENT_SAMPLE_READOUT_SUPPORT")
            used_slabs.append(list(support))
        supports.append(used_slabs)
    return (base, dim, forms, supports), None


def _problem(source, position, band, budget):
    base, dim, forms, _ = source
    count = len(forms) if position is None else position
    strict = count > 0
    width = dim + 1 + strict
    zeros = (ZERO,) * dim
    suffix = (ZERO,) if strict else ()
    budget.tick((len(base) + count + 4) * width)
    rows = [(coeff + (ZERO,) + suffix, upper) for coeff, upper in base]
    rows += [(zeros + (ONE,) + suffix, band[1]), (zeros + (-ONE,) + suffix, -band[0])]
    if strict:
        rows.append((zeros + (ZERO, -ONE), ZERO))
        # Every exact earlier low remains low-possible after its outward error allowance.
        rows.extend((coeff + (-ONE, ONE), allowance - offset) for coeff, offset, allowance in forms[:count])
    if position is not None:
        coeff, offset, allowance = forms[position]
        rows.append((tuple(-x for x in coeff) + (ONE,) + suffix, offset + allowance))
    objective = zeros + (ZERO, ONE) if strict else None
    return rows, width, objective


def _encode(result):
    if "multipliers" in result:
        return {"multipliers": _wire(result["multipliers"])}
    if "point" in result:
        return {"point": _wire(result["point"])}
    return {name: {"value": format_q(value), "point": _wire(point), "dual": _wire(weights)}
            for name, (value, point, weights) in result.items()}


def _decode(certificate, rows, width, objective, budget):
    require(type(certificate) is dict, "COMPARTMENT_SAMPLE_CERTIFICATE")
    if certificate.keys() == {"multipliers"}:
        return {"multipliers": _unwire(certificate["multipliers"], len(rows), budget)}
    if objective is None:
        require(certificate.keys() == {"point"}, "COMPARTMENT_SAMPLE_CERTIFICATE")
        return {"point": _unwire(certificate["point"], width, budget)}
    require(certificate.keys() == {"lower", "upper"}, "COMPARTMENT_SAMPLE_CERTIFICATE")
    result = {}
    for name, end in certificate.items():
        require(type(end) is dict and end.keys() == {"value", "point", "dual"}, "COMPARTMENT_SAMPLE_CERTIFICATE")
        result[name] = (_q(end["value"], budget), _unwire(end["point"], width, budget),
                        _unwire(end["dual"], len(rows), budget))
    return result


def _disposition(result):
    if "multipliers" in result:
        return INFEASIBLE
    if "upper" in result:
        require(result["upper"][0] >= ZERO, "COMPARTMENT_SAMPLE_MARGIN")
        if result["upper"][0] == ZERO:
            return NO_STRICT_MARGIN
    return POSSIBLE


def _entries(samples):
    return [(i, sample.label) for i, sample in enumerate(samples)] + [(None, None)]


def _report(request, queries, supports, reason):
    full = reason is None
    possible = ([row["label_s"] for row in queries[:-1] if row["status"] == POSSIBLE]
                if full else [sample["label_s"] for sample in request["samples"]])
    report = {**request, "status": COMPLETE if full else OPEN, "reason": reason,
              "possible_first_labels_s": possible,
              "nonattainment_possible": not full or queries[-1]["status"] == POSSIBLE,
              "readout_slab_supports_s": supports, "queries": queries,
              "physical_attainment_established": False}
    return {**report, "identity": digest(report)}


def first_sampled(rollout, samples, threshold_band, *, continuous=None, budget=None):
    """Return a certified outer set, keeping all labels when a required query remains open."""
    budget = Budget() if budget is None else budget
    request = _request(rollout, samples, threshold_band, continuous)
    try:
        source, reason = _source(rollout, samples, threshold_band, budget, continuous)
        if reason is not None:
            return _report(request, [], [], reason)
        queries = []
        for position, label in _entries(samples):
            rows, width, objective = _problem(source, position, threshold_band, budget)
            result = (affine_feasibility.solve(rows, width, budget=budget) if objective is None
                      else affine_projection.project_or_exclude(rows, width, ZERO, objective, budget=budget))
            queries.append({"label_s": label, "status": _disposition(result), "certificate": _encode(result)})
        return _report(request, queries, source[3], None)
    except VerificationError as error:
        if error.code not in _OPEN_LP_CODES:
            raise
        return _report(request, [], [], error.code)


def check(rollout, samples, threshold_band, report, *, continuous=None, budget=None):
    """Rebuild each exact query and check the supplied witnesses without optimizing."""
    budget = Budget() if budget is None else budget
    request = _request(rollout, samples, threshold_band, continuous)
    require(type(report) is dict and report.get("status") in {OPEN, COMPLETE}, "COMPARTMENT_SAMPLE_RESULT")
    require(report.get("identity") == digest({k: v for k, v in report.items() if k != "identity"}),
            "COMPARTMENT_SAMPLE_RESULT_IDENTITY")
    if report["status"] == OPEN:
        # An open result is safe without reconstructing the solve interruption.
        reason = report.get("reason")
        require(type(reason) is str and reason in _OPEN_LP_CODES | {
            "MISSING_THRESHOLD", "MISSING_ROLLOUT", "INCOMPLETE_ROLLOUT", "MISSING_SAMPLE_READOUT_OR_COVERAGE",
            "OPEN_CONTINUOUS_COMPARISON", "MISSING_CONTINUOUS_READOUT"}, "COMPARTMENT_SAMPLE_RESULT")
        require(report == _report(request, [], [], reason), "COMPARTMENT_SAMPLE_RESULT")
        return
    source, reason = _source(rollout, samples, threshold_band, budget, continuous)
    queries = report.get("queries")
    require(reason is None and type(queries) is list and len(queries) == len(samples) + 1,
            "COMPARTMENT_SAMPLE_RESULT")
    verified = []
    for (position, label), query in zip(_entries(samples), queries, strict=True):
        require(type(query) is dict and query.keys() == {"label_s", "status", "certificate"},
                "COMPARTMENT_SAMPLE_RESULT")
        rows, width, objective = _problem(source, position, threshold_band, budget)
        result = _decode(query["certificate"], rows, width, objective, budget)
        if "multipliers" in result or objective is None:
            affine_feasibility.check(rows, width, result, budget=budget)
        else:
            affine_projection.check(rows, width, ZERO, objective, result, budget=budget)
        verified.append({"label_s": label, "status": _disposition(result), "certificate": _encode(result)})
    require(report == _report(request, verified, source[3], None), "COMPARTMENT_SAMPLE_RESULT")
