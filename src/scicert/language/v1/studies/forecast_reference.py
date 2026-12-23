"""Paired operational reference at each frozen GC040 deadline.

One record supplies the product available for the UTC site/issue pair.
q1 through q6 are successive outlet means over (issue, issue+1h] through
(issue+5h, issue+6h]. The probability concerns at least one such mean
reaching threshold_m3_s. A dash denotes unavailable data or evidence.
The receiving clock applies to the finished product. Input availability
must precede or coincide with the comparator's own issuance.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import re

from .forecast_score import HOUR, _Examples, _csv, _mean, _need, _stamp


REFERENCE_HEADER = (
    "site,issue,forecast_start,issued_at,latest_input_available_at,received_at,"
    "forecast_sha256,receipt_sha256,threshold_m3_s,exceedance_probability,"
    "q1_m3_s,q2_m3_s,q3_m3_s,q4_m3_s,q5_m3_s,q6_m3_s"
)
_PIN = re.compile(r"sha256:[0-9a-f]{64}")
_NUMBER = re.compile(r"[0-9]+(?:\.[0-9]+|/[1-9][0-9]*)?")


def _value(text, where):
    if text == "-":
        return None
    _need(_NUMBER.fullmatch(text), f"{where} requires a nonnegative decimal or rational")
    return Q(text)


def _products(raw, slots, scales):
    products = {}
    for line, where, fields in _csv(raw, REFERENCE_HEADER, "operational reference"):
        site, clock, start, issued, latest, received, source, receipt, threshold, probability, *flows = fields
        deadline = _stamp(clock, where)
        key = site, deadline
        _need(key in slots and key not in products, f"{where} has an unknown or repeated deadline")
        level = _value(threshold, where)
        _need(_stamp(start, where) == deadline and (scales[site] is None or level == scales[site]),
              f"{where} changes the forecast interval or the site threshold")
        _need(all(pin == "-" or _PIN.fullmatch(pin) for pin in (source, receipt))
              and (source == "-" or source != receipt), f"{where} needs distinct SHA-256 evidence pins")
        publication, cut, arrival = (None if t == "-" else _stamp(t, where, 1)
                                     for t in (issued, latest, received))
        _need(arrival is None or publication is None or publication <= arrival,
              f"{where} has a receipt before issuance")
        missing = None in (publication, cut, arrival) or "-" in (source, receipt)
        late = (any(t is not None and t > deadline for t in (publication, cut, arrival))
                or publication is not None and cut is not None and cut > publication)
        p = _value(probability, where)
        _need(p is None or p <= 1, f"{where} probability exceeds one")
        products[key] = line, missing, late, p, tuple(_value(q, where) for q in flows)
    return products


def compare(slots, references, scales, raw: bytes):
    """Compare frozen predictions. Missing reports never reduce scheduled counts."""
    _need(slots, "A paired comparison requires scheduled deadlines")
    products = _products(raw, slots, scales)
    examples = _Examples()
    counts = Counter(scheduled=len(slots), supplied=len(products), missing_reference=0,
                     missing_reference_evidence=0, late_reference=0, late_candidate=0,
                     eligible_clocks=0)
    flow = Counter(scheduled=6 * len(slots), paired=0, missing_candidate=0, missing_reference=0,
                   missing_observation=0, excluded_by_clock=0)
    risk = Counter(scheduled=len(slots), paired=0, missing_candidate=0, missing_reference=0,
                   incomplete_observations=0, excluded_by_clock=0, observed_positives=0,
                   paired_positives=0, incomplete_with_observed_high=0)
    candidate_loss = reference_loss = candidate_error = reference_error = Q(0)
    for site, issue in sorted(slots, key=lambda k: (k[1], k[0])):
        i, row = slots[site, issue]
        line, missing, late, q, means = products.get((site, issue), (None, False, False, None, (None,) * 6))
        loc = dict(site=site, issue=issue, forecast_index=i, reference_line=line)
        eligible = True
        for reason, applies in (("missing_reference", line is None), ("missing_reference_evidence", missing),
                                ("late_reference", late), ("late_candidate", row["late_inputs"])):
            if applies:
                eligible = False
                counts[reason] += 1
                examples.add(reason, **loc)
        counts["eligible_clocks"] += eligible
        risk["excluded_by_clock"] += not eligible
        flow["excluded_by_clock"] += 6 * (not eligible)

        known, high = scales[site] is not None, False
        if not known:
            risk["missing_physical_threshold"] += 1
            examples.add("unavailable_physical_threshold", **loc)
        for h, y in enumerate(means, 1):
            x = row["hourly"][h - 1] if row["hourly"] else None
            observed, source_line, _ = references.get((site, issue + h * HOUR), (None, None, None))
            flow["missing_candidate"] += x is None
            flow["missing_reference"] += y is None
            flow["missing_observation"] += observed is None
            if observed is None:
                known = False
            elif scales[site] is not None and observed >= scales[site]:
                high = True
            if x is None or y is None or observed is None:
                examples.add("incomplete_hour", lead=h, observation_line=source_line,
                             candidate_missing=x is None, reference_missing=y is None, **loc)
            elif eligible:
                flow["paired"] += 1
                candidate_error += abs(x - observed)
                reference_error += abs(y - observed)

        # Never substitute a primary-onset probability for an exceedance probability.
        p = row.get("exceedance_probability")
        _need(p is None or type(p) is Q and 0 <= p <= 1,
              f"Invalid exceedance probability at forecast index {i}")
        risk["missing_candidate"] += p is None
        risk["missing_reference"] += q is None
        risk["incomplete_observations"] += not known
        risk["incomplete_with_observed_high"] += high and not known
        risk["observed_positives"] += high and known
        if eligible and known and p is not None and q is not None:
            risk["paired"] += 1
            risk["paired_positives"] += high
            candidate_loss += (p - int(high)) ** 2
            reference_loss += (q - int(high)) ** 2
        else:
            examples.add("unpaired_probability", known_high=high, complete_window=known,
                         candidate_missing=p is None, reference_missing=q is None, **loc)

    n, m = risk["paired"], flow["paired"]
    return dict(
        format="scicert-gc040-operational-comparison/1", conditional=True,
        source_sha256="sha256:" + sha256(raw).hexdigest(),
        complete=n == risk["scheduled"] and m == flow["scheduled"],
        counts=dict(counts), diagnostics=examples.rows,
        brier=dict(**risk, paired_candidate=_mean(candidate_loss, n),
                   paired_operational=_mean(reference_loss, n),
                   paired_no_warning=_mean(risk["paired_positives"], n),
                   paired_operational_minus_candidate=_mean(reference_loss - candidate_loss, n)),
        hourly=dict(**flow, paired_candidate_mae_m3_s=_mean(candidate_error, m),
                    paired_operational_mae_m3_s=_mean(reference_error, m),
                    paired_mae_reduction_m3_s=_mean(reference_error - candidate_error, m)),
        scope="Matched six-hour exceedance probabilities and matched hourly means. "
              "Missing and late counts can overlap. Positive reductions favor the candidate. "
              "Submitted clocks and digests do not authenticate custody or establish independent skill.")
