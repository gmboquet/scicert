"""Admission of an original interval state snapshot at a typed model opening."""

from scicert.campaign.scientific_provenance import Source, is_pin
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.rational import rational

from .exact_wire import parse_rational
from .modules import _expression_path
from .scientific_sensor import _contains
from .scientific_support import budget, fields, label, need
from .studies.archive_support import open_prediction_archive

FORMAT = "typed_opening_enclosure/1"
ANTECEDENT_FORMAT = "reviewed_antecedent_opening/1"
SNAPSHOT = "scicert-native-opening-state-snapshot/1"
ADMITTED = "AUTHENTICATED_TYPED_OPENING_ENCLOSURE"


def _model_opening(node, rows, system, cutoff, age):
    model = next((row for row in rows.values() if row.get("identity") == system), None)
    need(model is not None and model["category"] == "model" and "boundary_contract" in model["model"],
         "FORECAST_OPENING_MODEL", "select one physical model with a complete typed boundary opening", node)
    model = model["model"]
    clock = model["space_time"]["time"]
    need((clock.get("clock"), clock.get("epoch"), clock.get("kind")) == ("utc", "unix", "interval")
         and clock["endpoints"] in {"left_closed", "closed"}, "FORECAST_OPENING_TIME",
         "include the opening instant in the model UTC Unix interval", node)
    first = parse_rational(clock["seconds"][0])
    need(first.denominator == 1 and 0 <= first <= cutoff and cutoff - first <= age,
         "FORECAST_OPENING_TIME", "use an integer opening UTC within the preregistered age at cutoff", node)
    return model, clock, first


def _state_shape(node, model, clock, first, system, age):
    ports = {port["name"]: port for port in model["ports"] if port["role"] == "state"}
    planned = model["boundary_contract"]["opening"]
    need(bool(planned) and ports.keys() == planned.keys(), "FORECAST_OPENING_ROSTER",
         "initialize every typed model state exactly once", node)
    names = {}
    for name, enclosure in planned.items():
        port = ports[name]
        stamp = port["support"]["time"]
        need((stamp.get("clock"), stamp.get("epoch"), stamp.get("kind")) in
             {("utc", "unix", "point"), ("utc", "unix", "interval")}
             and _contains(stamp, first, first, (True, True)), "FORECAST_OPENING_TIME",
             "the typed state support must include the opening instant", node)
        names[name] = {"port_sha256": port["contract_identity"], "space": port["support"]["space"],
                       "frame": port["support"]["frame"], "dimension": port["unit"]["dimension"],
                       "planned_si": enclosure["value_si"], "admissible_si": enclosure["admissible_si"]}
    return {"model_sha256": system, "opening_utc_s": int(first), "maximum_age_s": age,
            "states": names, "model_clock": clock}


def opening_state_shape(node, rows, *, system, cutoff, maximum_age_s):
    """Share the typed model opening and admissible state roster across source routes."""
    model, clock, first = _model_opening(node, rows, system, cutoff, maximum_age_s)
    return _state_shape(node, model, clock, first, system, maximum_age_s)


def lower_opening_state(node, rows, *, system, cutoff):
    spec = fields(node, {"format", "source", "maximum_age_s", "construction_basis"})
    need(label(spec["format"]) == FORMAT, "FORECAST_OPENING_FORMAT", "select an original typed opening enclosure", node)
    age = budget(spec["maximum_age_s"])
    model, clock, first = _model_opening(node, rows, system, cutoff, age)
    position = _expression_path(spec["source"])
    selected = rows.get(position[0]) if position and len(position) == 1 else None
    need(selected is not None and selected["category"] == "dataset" and selected["data_role"] == "issue"
         and "source_contract" in selected, "FORECAST_OPENING_SOURCE",
         "select a typed observation snapshot enrolled on the forecast side", spec["source"])
    original = Source.from_wire(selected["source_contract"])
    need(original.kind == "observation" and original.event is not None and original.event.latest == first,
         "FORECAST_OPENING_SOURCE", "the observation event support must end at the model opening instant", spec["source"])
    derivation = label(spec["construction_basis"])
    need(is_pin(derivation), "FORECAST_OPENING_BASIS", "pin the declared snapshot construction and interpretation", node)
    shape = _state_shape(node, model, clock, first, system, age)
    contract = {"format": FORMAT, **shape, "construction_basis": derivation,
                "provider": original.provider, "consumer": original.consumer}
    return {"dataset": selected["identity"], "contract": contract, "contract_sha256": raw_digest(canonical(contract))}

def lower_archive_opening(node, rows, *, system, cutoff, issue):
    declared = None
    if node.kind == "record_value":
        declared = next((item["value"] for item in node["members"] if item["name"] == "format"), None)
    if declared is not None and declared.kind == "string" and declared["value"] == ANTECEDENT_FORMAT:
        from .scientific_antecedent_opening import lower_opening_state as lower_antecedent

        return lower_antecedent(node, rows, system=system, cutoff=cutoff, issue=issue)
    return lower_opening_state(node, rows, system=system, cutoff=cutoff)


def opening_datasets(enrollment):
    if enrollment.get("format") == ANTECEDENT_FORMAT:
        return frozenset(enrollment["datasets"])
    return frozenset({enrollment["dataset"]})


def open_issue_state(reader, enrollment, source, *, cutoff):
    """Read the selected source and admit the exact stated bounds and provenance."""
    contract = enrollment["contract"]
    original = open_prediction_archive(reader, enrollment["dataset"], source, cutoff=cutoff)
    snapshot = decode(original.raw)
    required = {"format", "contract_sha256", "estimate_utc_s", "construction_basis", "bounds_si"}
    require(type(snapshot) is dict and snapshot.keys() == required and canonical(snapshot) == original.raw
            and snapshot["format"] == SNAPSHOT and snapshot["contract_sha256"] == enrollment["contract_sha256"]
            and snapshot["construction_basis"] == contract["construction_basis"],
            "SCI_RSI_ISSUE_OPENING_ORIGINAL")
    stamp = snapshot["estimate_utc_s"]
    require(type(stamp) is int and stamp == contract["opening_utc_s"] and source.kind == "observation"
            and source.event is not None and source.event.latest == stamp <= cutoff
            and cutoff - stamp <= contract["maximum_age_s"] and
            (source.provider, source.consumer) == (contract["provider"], contract["consumer"]),
            "SCI_RSI_ISSUE_OPENING_CHRONOLOGY")
    bounds = snapshot["bounds_si"]
    require(type(bounds) is dict and bounds.keys() == contract["states"].keys(), "SCI_RSI_ISSUE_OPENING_ROSTER")
    missing = []
    for state, band in bounds.items():
        if band is None:
            missing.append(state)
            continue
        require(type(band) is list and len(band) == 2, "SCI_RSI_ISSUE_OPENING_BOUNDS")
        low, high = map(rational, band)
        planned = tuple(map(parse_rational, contract["states"][state]["planned_si"]))
        admissible = tuple(map(parse_rational, contract["states"][state]["admissible_si"]))
        require(admissible[0] <= planned[0] <= low <= high <= planned[1] <= admissible[1],
                "SCI_RSI_ISSUE_OPENING_BOUNDS")
    selected = {"status": ADMITTED if not missing else "OPEN_STATE_COMPONENTS",
                "contract_sha256": enrollment["contract_sha256"], "node": enrollment["dataset"],
                "model_sha256": contract["model_sha256"], "original_sha256": source.original,
                "source_sha256": source.identity, "construction_basis": contract["construction_basis"],
                "opening_utc_s": stamp, "forecast_ready_utc_s": original.availability.wire(), "model_clock": contract["model_clock"],
                "bounds_si": bounds, "missing_states": sorted(missing), "solver_initialization": "OPEN"}
    return {**selected, "receipt_sha256": raw_digest(canonical(selected))}


def opening_subject(policy, report, reads, *, cutoff, target):
    """Require the admitted opening receipt and the identical forecast-side source read."""
    opening = report.get("opening_state")
    if type(opening) is dict and opening.get("format") == ANTECEDENT_FORMAT:
        from .scientific_antecedent_opening import opening_subject as antecedent_subject

        return antecedent_subject(policy, report, reads, cutoff=cutoff, target=target)
    require(type(opening) is dict and opening.get("status") == ADMITTED and opening.get("missing_states") == []
            and is_pin(policy.get("opening_contract_sha256"))
            and opening.get("contract_sha256") == policy["opening_contract_sha256"]
            and opening.get("solver_initialization") == "OPEN",
            "SCI_RSI_ISSUE_OPENING_NOT_ADMITTED")
    pins = ("receipt_sha256", "original_sha256", "source_sha256", "model_sha256", "construction_basis", "node")
    require(all(is_pin(opening.get(key)) for key in pins)
            and type(opening.get("opening_utc_s")) is int and 0 <= opening["opening_utc_s"] <= cutoff
            and opening["receipt_sha256"] == raw_digest(canonical({key: value for key, value in opening.items()
                                                                  if key != "receipt_sha256"})),
            "SCI_RSI_ISSUE_OPENING_ORIGINAL")
    clock = opening.get("model_clock")
    require(type(clock) is dict and (clock.get("clock"), clock.get("epoch"), clock.get("kind")) == ("utc", "unix", "interval")
            and clock.get("endpoints") in {"closed", "left_closed"}
            and type(clock.get("seconds")) is list and len(clock["seconds"]) == 2
            and parse_rational(clock["seconds"][0]) == opening["opening_utc_s"]
            and _contains(clock, *target, (True, True)), "SCI_RSI_ISSUE_OPENING_TARGET")
    matching = [row for row in reads if row["node"] == opening["node"]]
    require(len(matching) == 1 and matching[0]["original"] == opening["original_sha256"]
            and matching[0]["forecast_readiness"]["source"] == opening["source_sha256"]
            and matching[0]["forecast_readiness"]["latest_required_availability"] == opening["forecast_ready_utc_s"],
            "SCI_RSI_ISSUE_OPENING_SOURCE_READ")
    return ({key: opening[key] for key in (*pins, "opening_utc_s", "forecast_ready_utc_s", "contract_sha256")},
            frozenset(opening[key] for key in (*pins, "contract_sha256")))
