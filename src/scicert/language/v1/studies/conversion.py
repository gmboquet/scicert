"""A closed, well-mixed 1:1 isomerization with a held-out end-time assay."""

from fractions import Fraction
import re

from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import VerificationError
from scicert.numerics.rational import format_q, rational


def _require(condition, reason):
    if not condition:
        raise ValueError(reason)


def _fields(record, keys):
    _require(type(record) is dict and set(record) == set(keys.split()), "Expected fields " + keys)
    return record


def _nonnegative(raw):
    try:
        x = rational(raw, max_bits=32)
    except VerificationError as exc:
        raise ValueError("Expected a reduced rational with 32-bit components") from exc
    _require(x >= 0, "Negative quantity")
    return x


def _quantity(record, unit, species=None):
    _fields(record, "unit value species" if species else "unit value")
    _require(record["unit"] == unit and record.get("species") == species, "Wrong species or unit")
    return _nonnegative(record["value"])


def _endpoint(a, b, z, steps):
    """Euler transfers the same increment from A to B. Here z = rate * duration."""
    _require(0 < z <= steps, "Each step requires 0 < rate * dt <= 1")
    # A(T) = a exp(-z). Taylor remainders have the sign of the next term.
    # Even and odd truncations bracket exp(-z) for every z >= 0.
    term = upper = Fraction(1)
    for i in range(1, 33):
        term *= -z / i
        upper += term
    lower = upper - term
    # 1 - x <= exp(-x), so Euler underestimates A and overestimates B.
    approx_a = a * (1 - z / steps) ** steps
    approx_b = b + (a - approx_a)
    lo = max(approx_a, a * lower)
    hi = min(a, a * upper)
    return approx_a, approx_b, (a + b - hi, a + b - lo), (lo - approx_a, hi - approx_a)


def _decision(interval, tolerance):
    if interval[1] <= tolerance:
        return "SUPPORTED"
    return "REFUTED" if interval[0] > tolerance else "INCONCLUSIVE"


def _bounds(interval):
    return {"lower": format_q(interval[0]), "upper": format_q(interval[1])}


def _assays(inputs, protocol, end, max_rows, prediction, error):
    records = _fields(inputs["records"], "role rows")
    reference = _fields(inputs["reference"], "role row")
    _require(records["role"] == "confirmation" and reference["role"] == "reference", "Invalid assay role")
    rows = records["rows"]
    _require(type(rows) is list and 1 <= len(rows) < max_rows, "Assay count must include a reference")
    fitted = protocol["fitted_assay_digests"]
    _require(type(fitted) is list and len(fitted) <= 64 and all(
        type(pin) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", pin) for pin in fitted
    ), "Invalid fitted assay inventory")
    used = set(fitted)
    _require(len(used) == len(fitted), "Duplicate fitted assay")
    _require(inputs["assay_operator"] == "identity-assay-row" and protocol["adapter"] == {
        "prediction": "reaction.amount_b", "measurement": "assay.amount_b", "support": "end"
    }, "Expected an explicit end-time B projection")
    measurement = _quantity(protocol["measurement_errors"], "mol", "B")
    projections = set()
    results, intervals = [], []
    for index, row in enumerate([*rows, reference["row"]]):
        _fields(row, "time amount_a amount_b")
        _require(_quantity(row["time"], "s") == end, "Assay outside the prediction support")
        _quantity(row["amount_a"], "mol", "A")
        observed = _quantity(row["amount_b"], "mol", "B")
        # The adapter consumes B at one fixed time. Changing unused A must
        # not let a confirmation measurement reappear as the reference.
        if index == len(rows):
            _require(observed not in projections, "Reused projected end-time assay")
        projections.add(observed)
        pin = raw_digest(canonical(row))
        _require(pin not in used, "Reused or fitted assay")
        used.add(pin)
        # The discrepancy changes by at most the sum of the two error bounds.
        gap = abs(prediction - observed)
        radius = error + measurement
        interval = (max(Fraction(0), gap - radius), gap + radius)
        intervals.append(interval)
        results.append({
            "role": "reference" if index == len(rows) else "confirmation",
            "sha256": pin, "observed_b_mol": format_q(observed),
            "absolute_residual_mol": format_q(gap), "discrepancy_mol": _bounds(interval),
        })
    worst = (max(x[0] for x in intervals), max(x[1] for x in intervals))
    return results, worst


def evaluate(inputs):
    """Check endpoint solver error and assay agreement as separate conditional claims."""
    _fields(inputs, "vessel lab_clock initial_a initial_b transfer_rate solver records reference "
            "assay_operator assurance_plan protocol")
    _require(inputs["assurance_plan"] == {
        "claims": ["product_accuracy", "assay_agreement"], "use": "synthetic-method-check",
        "scope": "conditional"
    }, "Invalid conversion assurance plan")
    vessel = _fields(inputs["vessel"], "kind molar_mass")
    mass = _fields(vessel["molar_mass"], "unit A B")
    _require(vessel["kind"] == "closed-well-mixed-isomerization" and mass["unit"] == "g/mol"
             and _nonnegative(mass["A"]) == _nonnegative(mass["B"]) > 0,
             "This method requires a closed 1:1 conversion with equal positive molar masses")
    _require(inputs["lab_clock"] == {"unit": "s", "origin": "reaction-start"}, "Wrong clock")
    p = _fields(inputs["protocol"], "intended_use observation_interval adapter measurement_errors "
                "numerical_tolerance agreement_tolerance fitted_assay_digests resource_limits")
    time = _fields(p["observation_interval"], "unit start end")
    end = _nonnegative(time["end"])
    _require(p["intended_use"] == "synthetic-method-check" and time["unit"] == "s"
             and time["start"] == "0/1" and end > 0, "Invalid scope or interval")
    limits = _fields(p["resource_limits"], "max_steps max_rows")
    solver = _fields(inputs["solver"], "method steps")
    n = solver["steps"]
    _require(solver["method"] == "forward-euler" and type(n) is int
             and type(limits["max_steps"]) is int and 1 <= n <= limits["max_steps"] <= 32
             and type(limits["max_rows"]) is int and 2 <= limits["max_rows"] <= 16,
             "Invalid solver or resource limit")
    a = _quantity(inputs["initial_a"], "mol", "A")
    b = _quantity(inputs["initial_b"], "mol", "B")
    rate = _quantity(inputs["transfer_rate"], "1/s")
    numerical = _quantity(p["numerical_tolerance"], "mol", "B")
    agreement = _quantity(p["agreement_tolerance"], "mol", "B")
    final_a, final_b, target, error = _endpoint(a, b, rate * end, n)
    assays, worst = _assays(inputs, p, end, limits["max_rows"], final_b, error[1])
    assumptions = ["Closed well-mixed 1:1 isomerization with constant positive rate and exact initial amounts."]
    return {
        "product_accuracy": {
            "decision": _decision(error, numerical),
            "evidence": {
                "end_s": format_q(end), "step_s": format_q(end / n), "steps": n,
                "euler_a_mol": format_q(final_a), "euler_b_mol": format_q(final_b),
                "mass_residual_g": format_q((final_a + final_b - a - b) * _nonnegative(mass["A"])),
                "solution_b_mol": _bounds(target), "absolute_error_mol": _bounds(error),
                "tolerance_mol": format_q(numerical),
            },
            "assumptions": assumptions,
            "limits": ["Endpoint only. The bound excludes parameter and model error."],
        },
        "assay_agreement": {
            "decision": _decision(worst, agreement),
            "evidence": {
                "end_s": format_q(end), "comparisons": assays, "maximum_discrepancy_mol": _bounds(worst),
                "tolerance_mol": format_q(agreement),
            },
            "assumptions": assumptions + ["The declared fit inventory is complete and assay errors are bounded."],
            "limits": ["Synthetic B assays only. Laboratory calibration and independent custody remain unverified."],
        },
    }
