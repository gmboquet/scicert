"""Evaluator-only comparison of one committed pair on a complete held selection.

The host supplies the compiled graph, committed forecasts and live custody.
Never place a result, asset identifier, read receipt or exception in the
proposer's session. A paired projection comparison cannot establish field
skill, decision correctness or improvement on a new population.
"""
from fractions import Fraction as Q
import re

from scicert.core.codec import raw_digest
from scicert.core.errors import VerificationError, require

from . import graph_prospective
from .ast import LanguageError
from .compiler import canonical, decode_json, digest
from .exact_wire import format_rational
from .graph_arithmetic import Box
from .graph_fit_data import _instrument
from .graph_inputs import MAX_ORIGINAL_BYTES, _amount, _original, _values
from .investigation_access import InvestigationInputs, PRIVATE, USES, _time
from .simulation_contract import MAX_PATHS


ARMS = ("baseline", "revised")
FORMAT = "scicert-graph-private-comparison/1"
METADATA = "scicert-graph-assessment-original/1"


def _pin(value):
    return type(value) is str and bool(re.fullmatch(r"sha256:[0-9a-f]{64}", value))


def _selection(graph, rows, cycle, stage):
    require(rows == {row["name"]: row for row in graph["nodes"]}
            and cycle == rows[cycle["name"]] and cycle["operation"] == "cycle",
            "PAIR_GRAPH")
    require(stage in PRIVATE and cycle["cycle"]["stage"] == stage, "PAIR_STAGE")
    assessment = rows[cycle["cycle"]["assessment"]]
    change = rows[cycle["fields"]["change"]]
    run = rows[cycle["fields"]["run"]]
    names = assessment["fields"]["observations"]
    paths = run["fields"]["paths"]
    require(1 <= paths <= MAX_PATHS and 1 <= len(names) <= 16
            and len(set(names)) == len(names) and set(names) == set(run["fields"]["projections"])
            and change["fields"]["comparison"] == assessment["name"], "PAIR_SELECTION")
    selected, slots = {}, set()

    def reserve(row, field):
        slot = row["fields"][field]
        require(slot not in slots and any(r["field"] == field and r["slot"] == slot
                and r["use"] == stage and USES[r["role"]] == stage for r in row["reads"]),
                "PAIR_SLOT")
        slots.add(slot)

    reserve(assessment, "groups")
    reserve(assessment, "reference")
    for name in names:
        match = rows[name]
        sensor = rows[match["fields"]["sensor"]]
        sensors = [sensor]
        if change["operation"] == "remeasure" and change["fields"]["site"] == name:
            sensors.append(rows[change["fields"]["sensor"]])
        source = rows[sensor["fields"]["readings"]]
        reserve(source, "asset")
        clock = source["measurement"]
        require(clock["phase"] == "assessment" and clock["sampling"] in {"instant", "mean"}
                and clock["issue_utc_s"] <= clock["start_utc_s"] <= clock["stop_utc_s"]
                and clock["issue_utc_s"] < clock["stop_utc_s"] <= clock["available_utc_s"]
                and "samples" not in source["fields"]
                and all(match["measurement"][k] == v for k, v in clock.items()), "PAIR_SUPPORT")
        for device in sensors:
            require(all(device["fields"].get(k) == sensor["fields"].get(k)
                        for k in ("readings", "support", "at"))
                    and device["type"] == sensor["type"]
                    and all(device["measurement"][k] == v for k, v in clock.items())
                    and "calibration_si" in device and "discrepancy" in device, "PAIR_INSTRUMENT")
            reserve(device, "calibration")
            reserve(device, "errors")
        selected[name] = match, source, sensors
    return assessment, paths, selected


def _boxes(selected, paths, predictions):
    require(type(predictions) is dict and predictions.keys() == selected.keys(), "PAIR_INCOMPLETE")
    boxes = {}
    for name, (_, source, _) in selected.items():
        values = predictions[name]
        require(type(values) is list and len(values) == paths, "PAIR_PATHS")
        boxes[name] = []
        for value in values:
            require(type(value) is list and len(value) == 2, "PAIR_INTERVAL")
            boxes[name].append(Box(*(_amount(source, v) for v in value)))
    return boxes


def scoring_originals(graph, rows, cycle, *, stage, groups, reference):
    """Encode metadata for independent registration before issue.

    groups maps every observation name to the group digest of its reading.
    reference supplies one [lo, hi] in exact SI n/d strings per joint path
    per observation. Each returned byte string needs its own signed sealed
    slot. This helper grants no access and does not attest any original.
    """
    assessment, paths, selected = _selection(graph, rows, cycle, stage)
    require(type(groups) is dict and groups.keys() == selected.keys() and all(map(_pin, groups.values())),
            "PAIR_GROUPS")
    _boxes(selected, paths, reference)
    return _metadata(graph, cycle, assessment, selected, stage, groups, reference)


def _metadata(graph, cycle, assessment, selected, stage, groups, reference):
    records, support = {}, {}
    common = {"format": METADATA, "graph": graph["identity"], "cycle": cycle["identity"],
              "stage": stage, "role": "score" if stage == "validate" else "confirm",
              "assessment": assessment["identity"], "protocol": assessment["fields"]["protocol"]}

    def emit(row, kind, **content):
        slot = row["fields"][kind]
        data = canonical({**common, "slot": slot, "kind": kind, **content})
        require(len(data) <= MAX_ORIGINAL_BYTES, "PAIR_METADATA_LIMIT")
        records[slot] = data

    for name, (match, source, sensors) in selected.items():
        support[name] = {
            "match": match["identity"], "source": source["identity"], "group": groups[name],
            "dimension": list(source["dimension"]), "clock": source["measurement"],
            "operator": match["fields"]["operator"], "prediction": match["measurement"]["prediction"],
            "baseline": sensors[0]["identity"], "revised": sensors[-1]["identity"],
        }
        for sensor in sensors:
            registration = {"instrument": sensor["identity"], "support": sensor["fields"]["support"],
                            "at": sensor["fields"].get("at"), "measurement": sensor["measurement"],
                            "dimension": list(source["dimension"])}
            emit(sensor, "calibration", **registration, domain_si=sensor["calibration_si"])
            emit(sensor, "errors", **registration, effects_si=sensor["discrepancy"])
    emit(assessment, "groups", observations=support)
    emit(assessment, "reference", observations=support, predictions=reference)
    return records


def _preflight(inventory, slots, readings, release, access, charge):
    """Check the entire selection before reserving any single-use original."""
    head, seen, revoked = access["journal"].snapshot()
    require(head == access["expected_head"], "CUSTODY_STALE_HISTORY")
    now = access["clock"]()
    require(_time(now) and callable(access.get("read")), "CUSTODY_HOST")
    body, _, authorization = release
    require(type(authorization) is dict and _time(authorization.get("issued_at"))
            and body["sealed_at"] < authorization["issued_at"] <= now, "PAIR_RELEASE")
    commitments = inventory._release(release, access, now)
    forbidden = revoked | access["trust"].withdrawn | access["trust"].advisories
    require(forbidden.isdisjoint(commitments), "CUSTODY_REVOKED")
    used = set(seen).union(access["exposed"])
    for slot in sorted(slots):
        availability = inventory._availability[slot]
        charge(None, 1 + len(availability.slots))
        require(not availability.exclusions and not availability.proxy
                and availability.stages == {body["stage"]} and availability.latest is not None
                and availability.latest <= now, "PAIR_AVAILABILITY")
        if slot not in readings:
            require(availability.latest <= inventory._cutoff, "PAIR_LATE_METADATA")
        if body["format"] == graph_prospective.FORMAT:
            graph_prospective.verify_times(body, authorization, access["signatures"], slots=availability.slots)
        lineage = set()
        for key in sorted(availability.slots):
            asset = inventory._assets[key]
            require(inventory._slots[key]["use"] == body["stage"] and asset.status == "sealed",
                    "PAIR_LINEAGE")
            lineage.update(asset.lineage() | {asset.location})
            basis = inventory._inventory._authorize(
                key, trust=access["trust"], now=now, max_age=access["max_age"],
                cutoff=inventory._assessment_cutoff, signatures=access["signatures"],
                attachments=access["attachments"])
            require(basis.isdisjoint(forbidden), "CUSTODY_REVOKED")
        require(lineage.isdisjoint(used), "CUSTODY_LEAKED_SPLIT")
        used.update(lineage)
    return now


def _instrument_limits(sensors, charge):
    records, radius = [], Q()
    for sensor in sensors:
        reported = _instrument(sensor, charge)
        effects = sensor["discrepancy"]
        noise = Q(effects["noise"])
        require(noise >= 0, "PAIR_ERRORS")
        margin = noise + abs(Q(effects["bias"]))
        radius = max(radius, margin)
        records.append({"sensor": sensor["identity"], "measurement": sensor["measurement"],
                        "calibration_input_si": sensor["calibration_si"], "effects_si": effects,
                        "response_domain_si": reported.wire(),
                        "possible": reported + Box(-margin, margin)})
    return records, radius


def _absolute(error):
    return Box(0 if error.lo <= 0 <= error.hi else min(abs(error.lo), abs(error.hi)), error.mag)


def _order(left, right):
    if left.hi < right.lo:
        return "BETTER"
    if left.lo > right.hi:
        return "WORSE"
    if left.lo == left.hi == right.lo == right.hi:
        return "TIED"
    return "UNRESOLVED"


def _compare(selected, limits, groups, readings, predictions, charge):
    # Match by joint path index throughout. No reweighting, clipping, selection
    # of the best member or summation of errors with different dimensions.
    matches, directions = {}, {"pair": set(), "baseline": set(), "revised": set()}
    compatible = True
    for name, (match, source, _) in selected.items():
        measured, data = readings[name]
        instruments, radius = limits[name]
        for record in instruments:
            overlap = record.pop("possible").intersect(measured) is not None
            record["measurement_overlaps_domain_with_error"] = overlap
            compatible &= overlap
        # Marginalize the full signed shared effect. Use the larger error
        # allowance under a response change, never infer cancellation.
        target = measured + Box(-radius, radius)
        paths = []
        for index in range(len(predictions["baseline"][name])):
            charge(match, 16)
            values = {k: v[name][index] for k, v in predictions.items()}
            residuals = {k: v - target for k, v in values.items()}
            errors = {k: _absolute(v) for k, v in residuals.items()}
            directions["pair"].add(_order(errors["revised"], errors["baseline"]))
            for arm in ARMS:
                directions[arm].add(_order(errors[arm], errors["reference"]))
            paths.append({"path": index, "predicted_si": {k: v.wire() for k, v in values.items()},
                          "residual_si": {k: v.wire() for k, v in residuals.items()},
                          "absolute_error_si": {k: v.wire() for k, v in errors.items()},
                          "revised_minus_baseline_si": (errors["revised"] - errors["baseline"]).wire()})
        matches[name] = {"match": match["identity"], "group": groups[name], "source": source["identity"],
                         "slot": source["fields"]["asset"], "measurement": source["measurement"],
                         "unit": data["unit"], "dimension": list(source["dimension"]),
                         "observed_si": measured.wire(), "error_radius_si": format_rational(radius),
                         "target_si": target.wire(), "instruments": instruments, "paths": paths}
    order = {key: next(iter(values)) if len(values) == 1 else "UNRESOLVED"
             for key, values in directions.items()}
    return matches, order, compatible


def _issued(rows, selected, inventory, sealed_at):
    timelines = {row["identity"]: row["measurement"] for row in rows.values()
                 if row["operation"] == "timeline" and "measurement" in row}
    for _, source, _ in selected.values():
        issue = source["measurement"]["issue_utc_s"]
        clock = timelines[source["support"]["clock"]]
        require(issue == inventory._cutoff == clock["issue_utc_s"]
                and issue <= sealed_at <= issue + clock["reserve_s"]
                and sealed_at < source["measurement"]["available_utc_s"], "PAIR_SEAL_TIME")


def _identified(record):
    return record["identity"] == digest({k: v for k, v in record.items() if k != "identity"})


def _arms(graph, cycle, assessment, inventory, pair, stage, selected, paths):
    require(pair["format"] == "scicert-graph-cycle/1" and pair["mode"] == cycle["cycle"]["mode"] == "custody"
            and _pin(pair["registration"]) and _identified(pair), "PAIR_REGISTRATION")
    require(pair["member"] == pair["inventory"] == inventory.identity
            and pair["graph"] == graph["identity"] and pair["cycle"] == cycle["identity"]
            and pair["assessment"] == assessment["identity"] and pair["stage"] == stage,
            "PAIR_BINDING")
    require(type(pair["arms"]) is dict and set(pair["arms"]) == set(ARMS), "PAIR_ARMS")
    forecasts = {}
    for arm in ARMS:
        entry = pair["arms"][arm]
        require(entry["status"] in {"CONDITIONAL", "INCONCLUSIVE", "REFUSED"}
                and _identified(entry) and "cost" in entry
                and (entry["decision"] is None or type(entry["decision"]) is bool), "PAIR_ARM")
        require(entry["status"] != "REFUSED", "PAIR_REFUSED_ARM")
        forecasts[arm] = _boxes(selected, paths, entry["predictions"])
    return forecasts


def assess_pair(graph, rows, cycle, pair, *, inventory, seal, stage, authorization, access, completion=None):
    """Compare an already issued pair once. Return a private, non-authorizing record.

    A denied or incomplete measurement never disappears from the denominator.
    Read receipts cover completed reads. A failed physical contact may already
    have consumed its reservation, so retain attempts and the final journal head.
    """
    report = {
        "format": FORMAT, "member": inventory.identity if type(inventory) is InvestigationInputs else None,
        "stage": stage if stage in ("validate", "confirm") else None, "seal": seal if _pin(seal) else None,
        "status": "UNAVAILABLE", "verdict": "UNRESOLVED", "candidate": None, "assessment": None,
        "failure": None, "vs_reference": dict.fromkeys(ARMS, "UNRESOLVED"), "matches": {},
        "access_head": None, "reads": [], "attempted_slots": [], "work": 0, "private": True,
        "authority": dict.fromkeys(("read", "feedback", "selection", "transfer", "deployment"), False),
        "limitations": [
            "Absolute error concerns the registered reported aggregate on each joint path.",
            "No event timing, lead, decision utility, population risk or field skill follows.",
            "Marginal bounds retain signed bias uncertainty without assuming cancellation.",
            "A single opportunity cannot establish a transferable improvement.",
        ],
    }
    reader = journal = None

    def charge(_row, amount=1):
        report["work"] += amount

    def read(slot):
        report["attempted_slots"].append(slot)
        charge(None)
        raw = reader(slot)
        charge(None, 1 + len(raw) // 1024)
        require(len(raw) <= MAX_ORIGINAL_BYTES, "PAIR_ORIGINAL_LIMIT")
        return raw

    try:
        charge(None)
        candidate = canonical(pair)
        pair = decode_json(candidate)
        require(type(inventory) is InvestigationInputs and inventory._source_graph == graph
                and inventory._graph == graph["identity"], "PAIR_INVENTORY")
        assessment, paths, selected = _selection(graph, rows, cycle, stage)
        report.update(candidate=raw_digest(candidate), graph=graph["identity"], cycle=cycle["identity"],
                      assessment=assessment["identity"], protocol=assessment["fields"]["protocol"],
                      issue_utc_s=inventory._cutoff, assessment_cutoff=inventory._assessment_cutoff,
                      required_matches=list(selected), path_count=paths)
        forecasts = _arms(graph, cycle, assessment, inventory, pair, stage, selected, paths)
        report["arms"] = {k: {field: pair["arms"][k][field]
                              for field in ("status", "decision", "identity")} for k in ARMS}
        limits = {name: _instrument_limits(sensors, charge) for name, (_, _, sensors) in selected.items()}
        sources = {name: source["fields"]["asset"] for name, (_, source, _) in selected.items()}
        groups = {name: inventory._assets[slot].group for name, slot in sources.items()}
        access = dict(access)
        access["exposed"] = tuple(access["exposed"])
        journal = access["journal"]
        release = graph_prospective.release_statement(
            inventory, candidate, seal=seal, stage=stage, journal=journal,
            completion=completion, selected=set(sources.values()), now=access["clock"]() if completion else None)
        if completion is not None:
            graph_prospective.verify_times(release[0], authorization, access["signatures"])
            report.update(completion=completion.identity, arrivals=release[0]["arrivals"],
                          realized_ancestry=graph_prospective.realized(completion, stage, set(sources.values())))
            inventory = completion
        sealed_at = release[0]["sealed_at"]
        report.update(sealed_at=sealed_at, release=release[1])
        _issued(rows, selected, inventory, sealed_at)
        require(all(map(_pin, groups.values())), "PAIR_GROUPS")
        # The comparator's values are independent. All other registrations
        # are completely specified and can be checked before the first read.
        metadata = _metadata(graph, cycle, assessment, selected, stage, groups, None)
        ref = assessment["fields"]["reference"]
        metadata.pop(ref)
        required = set(metadata) | set(sources.values()) | {ref}
        at = _preflight(inventory, required, set(sources.values()), (*release, authorization), access, charge)
        report.update(authorized_at=authorization["issued_at"], preflight_at=at)
        require(all(inventory._assets[k].original == raw_digest(v) for k, v in metadata.items()),
                "PAIR_REGISTRATION")
        if completion is None:
            reader = inventory.scoring_reader(candidate, stage=stage, seal=seal,
                                              authorization=authorization, access=access)
        else:
            # The pair was sealed on the pending plan. Authorize the new
            # selection only through the subject which binds both plans.
            reader = inventory._reader(stage, access, (*release, authorization))
        raw = read(ref)
        record = decode_json(raw)
        reference = record["predictions"]
        forecasts["reference"] = _boxes(selected, paths, reference)
        require(raw == _metadata(graph, cycle, assessment, selected, stage, groups, reference)[ref],
                "PAIR_REFERENCE")
        for key in sorted(metadata):
            require(read(key) == metadata[key], "PAIR_REGISTRATION")
        readings = {}
        for name, slot in sources.items():
            source = selected[name][1]
            data = _original(source, read(slot), slot, "asset")
            measured, = _values(source, data, 1, charge)
            readings[name] = measured, data
        matches, order, compatible = _compare(selected, limits, groups, readings, forecasts, charge)
        report["reads"] = reader.receipts
        head, _, revoked = journal.snapshot()
        for receipt in report["reads"]:
            custody = receipt["custody"]
            require(custody["at"] >= at, "CUSTODY_CLOCK")
            at = custody["checked_at"]
            require(revoked.isdisjoint(custody["basis"]), "CUSTODY_REVOKED")
        require(head == report["reads"][-1]["custody"]["access_head"], "CUSTODY_STALE_HISTORY")
        report.update(matches=matches, status="INCONCLUSIVE", assessed_at=at, access_head=head)
        if not compatible:
            report["limitations"].append("A measurement contradicts a registered response domain plus error.")
        elif any(entry["status"] != "CONDITIONAL" for entry in report["arms"].values()):
            report["limitations"].append("At least one forecast remains inconclusive.")
        else:
            report["vs_reference"] = {k: order[k] for k in ARMS}
            if order["pair"] == "UNRESOLVED":
                report["limitations"].append("Error bounds overlap or matched paths disagree on the ordering.")
            else:
                report.update(status="PAIRED", verdict={"BETTER": "REVISED_BETTER", "WORSE": "BASELINE_BETTER",
                                                        "TIED": "TIED"}[order["pair"]])
    except (VerificationError, LanguageError) as exc:
        report["failure"] = exc.code
    except (KeyError, TypeError, ValueError, AttributeError, ArithmeticError, OSError, RuntimeError):
        # Host exceptions may include raw private material or locators.
        report["failure"] = "PAIR_UNAVAILABLE"
    if report["failure"] is not None:
        if reader is not None:
            report["reads"] = reader.receipts
        if journal is not None:
            try:
                report["access_head"] = journal.snapshot()[0]
            except (VerificationError, OSError, AttributeError, TypeError, RuntimeError):
                report["limitations"].append("The final custody head is unavailable.")
    try:
        return {**report, "identity": digest(report)}
    except LanguageError:
        # Full originals and access evidence remain in independent custody.
        report.update(status="UNAVAILABLE", failure="PAIR_REPORT_LIMIT", verdict="UNRESOLVED",
                      vs_reference=dict.fromkeys(ARMS, "UNRESOLVED"), matches={}, reads=[])
        return {**report, "identity": digest(report)}
