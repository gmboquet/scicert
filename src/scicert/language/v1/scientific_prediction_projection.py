"""Wire format for exact retained forecast projections in the held comparison phase."""

from dataclasses import dataclass

from scicert.campaign.scientific_provenance import is_pin
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.rational import rational

from .studies.archive_support import Sample, Trace, Window

PAIR = "scicert-sealed-held-projection-pair/1"
PANEL = "scicert-held-forecast-projection-panel/1"
SOURCE_FORMAT = "sealed_projection_pair/1"


def projection_scope(compiled, row, request, *, mean):
    """Name the exact comparison plus the physical support common to both panels."""
    comparison = row["comparison"]
    observable = comparison["observable"]
    require(observable["status"] == "DECLARED_COMMON_OBSERVABLE", "SCI_RSI_PROJECTION_OBSERVABLE")
    physical = {"location": request["site"], "unit": "m^3/s", "sampling": "mean" if mean else "point",
                "physical_support_utc_s": list(request["support_utc_s"]), "step_s": request["step_s"],
                "label_count": (request["labels_utc_s"][1] - request["labels_utc_s"][0]) // request["step_s"],
                "response": observable["predicted_sampling"], "quantity_support": observable["predicted_support"]}
    return {"compilation_sha256": compiled["identity"], "candidate_source_sha256": row["origin"]["source_sha256"],
            "validation_sha256": row["identity"], "experiment_sha256": comparison["prediction"],
            "operator_sha256": comparison["operator"], "archive_request_sha256": raw_digest(canonical(request)),
            "baseline_original_sha256": request["prediction_projection"]["baseline_original"],
            "physical": physical, "physical_sha256": raw_digest(canonical(physical))}


def _original(raw):
    require(type(raw) is bytes and bool(raw), "SCI_RSI_PROJECTION_ORIGINAL")
    obj = decode(raw)
    require(type(obj) is dict and canonical(obj) == raw, "SCI_RSI_PROJECTION_ORIGINAL")
    return obj


def _sampling(physical, ordinal):
    left = physical["physical_support_utc_s"][0] + ordinal * physical["step_s"]
    right = left + physical["step_s"] if physical["sampling"] == "mean" else left
    return Window(left, right)


def _panel(record, scope, *, member):
    require(type(record) is dict and set(record) == {"original", "original_sha256"}, "SCI_RSI_PROJECTION_ORIGINAL")
    body = record["original"]
    require(type(body) is dict and body.keys() == {"format", "physical_sha256", "source_sha256", "compilation_sha256",
                                                   "experiment_sha256", "producer_receipt_sha256", "rows"}
            and body["format"] == PANEL, "SCI_RSI_PROJECTION_PANEL")
    original = canonical(body)
    pin = raw_digest(original)
    require(record["original_sha256"] == pin and body["physical_sha256"] == scope["physical_sha256"]
            and all(is_pin(body[field]) for field in ("source_sha256", "compilation_sha256", "experiment_sha256",
                                                     "producer_receipt_sha256")), "SCI_RSI_PROJECTION_ORIGINAL")
    if member == "baseline":
        require(pin == scope["baseline_original_sha256"], "SCI_RSI_PROJECTION_BASELINE")
    else:
        require((body["source_sha256"], body["compilation_sha256"], body["experiment_sha256"]) ==
                (scope["candidate_source_sha256"], scope["compilation_sha256"], scope["experiment_sha256"]),
                "SCI_RSI_PROJECTION_CANDIDATE")
    physical = scope["physical"]
    rows = body["rows"]
    require(type(rows) is list and len(rows) == physical["label_count"], "SCI_RSI_PROJECTION_ROSTER")
    selected = []
    for ordinal, row in enumerate(rows):
        require(type(row) is dict and row.keys() == {"support_utc_s", "bounds_si", "producer_row_sha256"}
                and type(row["support_utc_s"]) is list and all(type(stamp) is int for stamp in row["support_utc_s"])
                and is_pin(row["producer_row_sha256"]), "SCI_RSI_PROJECTION_ROW")
        support = _sampling(physical, ordinal)
        require(row["support_utc_s"] == support.wire(), "SCI_RSI_PROJECTION_SUPPORT")
        band = row["bounds_si"]
        if band is not None:
            require(type(band) is list and len(band) == 2 and all(type(value) is str for value in band),
                    "SCI_RSI_PROJECTION_BAND")
            band = tuple(map(rational, band))
            require(band[0] <= band[1], "SCI_RSI_PROJECTION_BAND")
        trace = Trace.record("retained_forecast_projection_band", {"panel_original_sha256": pin, "member": member,
                             "panel_row": ordinal, "operator_sha256": scope["operator_sha256"],
                             "physical_sha256": scope["physical_sha256"], "producer_receipt_sha256": body["producer_receipt_sha256"],
                             "producer_row_sha256": row["producer_row_sha256"]})
        selected.append(Sample(support, physical["location"], physical["unit"], physical["sampling"], band,
                               None, trace, "absent_committed_projection_band" if band is None else None))
    lineage = frozenset({*(body[field] for field in ("source_sha256", "compilation_sha256", "experiment_sha256",
                                                   "producer_receipt_sha256")),
                         *(row["producer_row_sha256"] for row in rows)})
    return ProjectionPanel(original, pin, tuple(selected), lineage)


@dataclass(frozen=True)
class ProjectionPanel:
    original: bytes
    identity: str
    samples: tuple[Sample, ...]
    lineage: frozenset[str]


@dataclass(frozen=True)
class RetainedProjection:
    original: bytes
    identity: str
    baseline: ProjectionPanel
    candidate: ProjectionPanel

    def evidence(self):
        return {"prediction_binding": "SEALED_PROJECTION_ORIGINALS", "sealed_pair_sha256": self.identity,
                "baseline_original_sha256": self.baseline.identity, "candidate_original_sha256": self.candidate.identity,
                "physical_model_replay": "OPEN", "prediction_bands_independently_verified": False}


def load_projection_pair(raw, scope):
    """Decode the exact canonical pair selected by the existing prerelease forecast seal."""
    body = _original(raw)
    require(body.keys() == {"format", "scope_sha256", "baseline", "candidate"} and body["format"] == PAIR
            and body["scope_sha256"] == raw_digest(canonical(scope)), "SCI_RSI_PROJECTION_SCOPE")
    baseline = _panel(body["baseline"], scope, member="baseline")
    candidate = _panel(body["candidate"], scope, member="candidate")
    return RetainedProjection(raw, raw_digest(raw), baseline, candidate)


def pack_projection_pair(scope, *, baseline, candidate):
    """Assemble two existing canonical projection originals for independent sealing."""
    def member(raw):
        return {"original": _original(raw), "original_sha256": raw_digest(raw)}

    raw = canonical({"format": PAIR, "scope_sha256": raw_digest(canonical(scope)),
                     "baseline": member(baseline), "candidate": member(candidate)})
    return load_projection_pair(raw, scope).original
