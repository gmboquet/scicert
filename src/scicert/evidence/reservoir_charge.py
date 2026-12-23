"""Bound trap fill from dated source conversion, stage losses, capture and finite capacity."""
from collections.abc import Mapping
from fractions import Fraction

from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from . import basin_thermal_history as thermal
from . import joint_chronology as dates

REQUEST = "scicert-reservoir-charge-request/1"
LAW = "scicert-stagewise-petroleum-charge/1"
ORDER = "carry-over-retention-then-end-of-stage-delivery-then-spill/v1"
SINKS = ("unexpelled", "migration_loss", "bypassed", "escaped", "spilled")
QUANTITIES = ("retained","expelled","unexpelled","migration_loss","bypassed","captured","escaped","spilled","generated",
              "remaining_source", "cumulative_generated", "cumulative_losses")
ZERO = (Fraction(),Fraction())


def _bounded(pair, maximum=None):
    lo,hi=dates._interval(pair)
    require(lo >= 0 and (maximum is None or hi <= maximum), "RESERVOIR_CHARGE_RANGE")
    return lo,hi


def _product(left,right):
    return left[0]*right[0], left[1]*right[1]


def _complement(fraction):
    return 1-fraction[1],1-fraction[0]


def _advance(previous, generated, stage):
    expelled = _product(generated,stage["expelled_fraction"])
    delivered = _product(expelled,stage["migration_survival"])
    captured = _product(delivered,stage["trap_capture"])
    carried = _product(previous,stage["carry_over_retention"])
    available = tuple(a+b for a,b in zip(carried,captured,strict=True))
    cap = stage["capacity_kg"]
    return {"retained":(min(available[0],cap[0]),min(available[1],cap[1])),
            "expelled":expelled, "unexpelled":_product(generated,_complement(stage["expelled_fraction"])),
            "migration_loss":_product(expelled,_complement(stage["migration_survival"])),
            "bypassed":_product(delivered,_complement(stage["trap_capture"])), "captured":captured,
            "escaped":_product(previous,_complement(stage["carry_over_retention"])),
            "spilled":(max(0,available[0]-cap[1]),max(0,available[1]-cap[0])), "generated":generated}


def _charge_parameters(law, model, checkpoints, formation, trap):
    thermal._fields(law,("format","order","formation","trap","source_rock_tonnes","initial_retained_kg","stages"))
    dates._id(trap)
    require(law["format"] == LAW and law["order"] == ORDER and law["formation"] == formation
            and law["trap"] == trap, "RESERVOIR_CHARGE_BINDING")
    source_mass = _product(_bounded(law["source_rock_tonnes"]), _bounded(model["initial_organic_potential_kg_per_tonne"]))
    initial = _bounded(law["initial_retained_kg"])
    fractions = ("expelled_fraction", "migration_survival", "trap_capture", "carry_over_retention")
    stages = {}
    stage_rows = dates._rows(law["stages"], 24)
    require(len(stage_rows) == len(checkpoints)-1, "RESERVOIR_CHARGE_STAGES")
    for older, younger, row in zip(checkpoints[:-1], checkpoints[1:], stage_rows, strict=True):
        thermal._fields(row, ("older_event", "younger_event", "capacity_kg", *fractions))
        require((row["older_event"], row["younger_event"]) == (older, younger), "RESERVOIR_CHARGE_STAGES")
        stages[younger] = {**{k: _bounded(row[k], 1) for k in fractions}, "capacity_kg": _bounded(row["capacity_kg"])}
    return source_mass, initial, stages


def _trajectory(y_bounds, ages, checkpoints, rates, source_mass, initial, stages):
    """Propagate source, trap and exclusive losses on one shared dated cell."""
    def dose_bounds(affines):
        lo, hi = affines
        return min(thermal._at(lo, y) for y in y_bounds), max(thermal._at(hi, y) for y in y_bounds)

    # Keep both ends of cumulative dose affine in the SAME deposition parameter.
    # An older-stage duration can increase as the next duration decreases.
    cumulative = [ZERO, ZERO]
    previous_dose = losses = ZERO
    state = initial
    records = {}
    for older, younger, rate in zip(checkpoints[:-1], checkpoints[1:], rates, strict=True):
        duration = tuple(a-b for a,b in zip(ages[older], ages[younger], strict=True))
        require(all(thermal._at(duration, y) >= 0 for y in y_bounds), "BASIN_THERMAL_REVERSED_TIME")
        increments = [tuple(Fraction(k)*d for d in duration) for k in rate]
        remaining = (thermal._survival(previous_dose[1])[0], thermal._survival(previous_dose[0])[1])
        generated = _product(_product(source_mass, remaining), thermal._conversion(dose_bounds(increments)))
        flows = _advance(state, generated, stages[younger])
        cumulative = [tuple(x+y for x,y in zip(total,step,strict=True))
                      for total,step in zip(cumulative,increments,strict=True)]
        previous_dose = dose_bounds(cumulative)
        converted = thermal._conversion(previous_dose)
        flows["converted_fraction"] = converted
        flows["remaining_source"] = _product(source_mass, _complement(converted))
        flows["cumulative_generated"] = _product(source_mass, converted)
        # Total external losses also equal initial trap charge plus all generation
        # less current retention. Intersect this balance with the five loss sums.
        summed = tuple(losses[i] + sum(flows[k][i] for k in SINKS) for i in (0,1))
        total = tuple(a+b for a,b in zip(initial, flows["cumulative_generated"], strict=True))
        state = flows["retained"]
        losses = max(summed[0], total[0]-state[1]), min(summed[1], total[1]-state[0])
        require(losses[0] <= losses[1], "RESERVOIR_CHARGE_BALANCE")
        flows["cumulative_losses"] = losses
        records[younger] = flows
    return records


def evaluate(request, *, adopted_digest, attachments):
    require(type(request) is bytes and raw_digest(request)==adopted_digest and isinstance(attachments,Mapping),
            "RESERVOIR_CHARGE_REQUEST")
    q=decode(request,dates.LIMITS)
    thermal._fields(q,("format","thermal_request","charge_law","formation","trap","checkpoint","quantity"))
    require(q["format"]==REQUEST and q["quantity"] in QUANTITIES, "RESERVOIR_CHARGE_REQUEST")
    def original(key):
        require(type(key) is str, "RESERVOIR_CHARGE_ORIGINAL")
        data=attachments.get(key)
        require(type(data) is bytes and raw_digest(data)==key,"RESERVOIR_CHARGE_ORIGINAL")
        return data
    thermal_raw=original(q["thermal_request"])
    ask=decode(thermal_raw,dates.LIMITS)
    thermal._fields(ask,("format","request_id","formation","chronology","checkpoints_oldest_first","model","observations"))
    require(type(ask["observations"]) is list and all(type(r) is dict for r in ask["observations"]),
            "RESERVOIR_CHARGE_THERMAL_INPUTS")
    dates_request=decode(original(ask["chronology"]),dates.LIMITS)
    require(type(dates_request) is dict and type(dates_request.get("controls")) is list and
            all(type(r) is dict for r in dates_request["controls"]), "RESERVOIR_CHARGE_THERMAL_INPUTS")
    keys=[ask["chronology"],ask["model"],dates_request.get("model"),dates_request.get("calibration"),
          *(r.get("source") for r in dates_request["controls"]),*(r.get("source") for r in ask["observations"])]
    files={key:original(key) for key in keys}
    result=thermal.evaluate_basin_thermal_history(thermal_raw,adopted_digest=q["thermal_request"],attachments=files)
    model=decode(files[ask["model"]],dates.LIMITS)
    law=decode(original(q["charge_law"]),dates.LIMITS)
    checkpoints=ask["checkpoints_oldest_first"]
    require(q["formation"] == ask["formation"] and q["checkpoint"] in checkpoints[1:], "RESERVOIR_CHARGE_BINDING")
    source_mass,initial,stages = _charge_parameters(law, model, checkpoints, q["formation"], q["trap"])
    # The upstream thermal verification checked these exact originals. Reuse its
    # fitted polygons without applying the held-out maturity observations to them.
    _,sections=dates._model(decode(files[dates_request["model"]],dates.LIMITS))
    locations={event["id"]:dates._location(event) for event in dates_request["events"]}
    by_history={}
    for chronology,scenarios in result["scenarios"].items():
        ages={event:dates._age(locations[event],sections[chronology]) for event in checkpoints}
        histories=by_history[chronology]={}
        for name,scenario in scenarios.items():
            ranges = {event:{k:[] for k in QUANTITIES} for event in checkpoints[1:]}
            for cell in scenario["fit_outer_polygons"]:
                parameters=[Fraction(y) for _,y in cell]
                records = _trajectory(parameters, ages, checkpoints, scenario["rate_per_year"], source_mass, initial, stages)
                for younger,flows in records.items():
                    for key in QUANTITIES:
                        ranges[younger][key].append(flows[key])
            quantities={event:{k:dates._merge(bounds) for k,bounds in values.items()} for event,values in ranges.items()}
            histories[name]={"thermal_fit_decision":scenario["fit_decision"],
                             "thermal_joint_fit_heldout_decision":scenario["joint_fit_heldout_decision"],"stage_mass_kg":quantities,
                             "requested_mass_kg":quantities[q["checkpoint"]][q["quantity"]]}
    return {"format":"scicert-reservoir-charge-result/1","status":"OPEN","formation":q["formation"],"trap":q["trap"],
            "checkpoint":q["checkpoint"],"quantity":q["quantity"],"unit":"kg","order":ORDER,"scenarios":by_history,
            "request":adopted_digest,"charge_law":q["charge_law"],"thermal_request":q["thermal_request"],
            "originals":sorted({*files,q["thermal_request"],q["charge_law"]}),
            "support":"outer bounds after dated controls and source-rock fit measurements",
            "joint_attainability_established":False,
            "migration_law_empirically_qualified":False,"reservoir_presence_established":False,
            "production_established":False,"native_proof_established":False}
