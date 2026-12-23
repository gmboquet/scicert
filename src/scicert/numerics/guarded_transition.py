"""Propagate a first threshold time, affine reset, and autonomous post-event flow."""
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.types import unit_type
from . import hybrid_coupling as hybrid
from . import nonlinear_coupling as ode
from .rational import rational, format_q
from .threshold_time import _threshold_with_enclosure

REQUEST = "scicert-guarded-transition-request/1"
TRAJECTORY = "scicert-guarded-transition-trajectory/1"


def _portion(model, rows, proof, start, end, *, clip_stage=None):
    """Union of conservative component boxes on an elapsed-time interval."""
    names, scales, _, _ = ode._model(model)
    curves = [(list(map(rational,r["knots"])), list(map(rational,r["values"]))) for r in rows]
    boxes = []
    for stage in proof["stages"]:
        a, b = map(rational, stage["interval"])
        lo, hi = max(a, start), min(b, end)
        if hi < lo:
            continue
        radius = rational(stage["weighted_error_upper"])
        box = []
        for (grid,values), scale in zip(curves,scales,strict=True):
            x,y = sorted(ode._interpolate(grid,values,t) for t in (lo,hi))
            box.append((x-radius*scale, y+radius*scale))
        if clip_stage is not None:
            i, level = clip_stage
            if not box[i][0] <= level <= box[i][1]:
                continue
            box[i] = (level, level)
        boxes.append(box)
    require(boxes, "GUARDED_EMPTY_STAGE_UNION")
    return [(min(box[i][0] for box in boxes), max(box[i][1] for box in boxes)) for i in range(len(names))]


def verify_guarded_transition(request, *, expected_request_digest, attachments):
    """Check one irreversible threshold switch and fixed final physical time."""
    require(type(request) is bytes and raw_digest(request) == expected_request_digest, "GUARDED_REQUEST_BINDING")
    q = decode(request, ode.LIMITS)
    keys = ("before_model","before_request","before_trajectory","guard","after_model","after_trajectory")
    hybrid._fields(q, ("format", *keys, "reset", "final_time", "elapsed_grids", "endpoint"))
    require(q["format"] == REQUEST, "GUARDED_REQUEST")
    def original(key):
        identity = q[key]
        ode._digest(identity)
        raw = attachments.get(identity)
        require(type(raw) is bytes and raw_digest(raw) == identity, "GUARDED_ORIGINAL")
        return raw

    before, initial, traj, guard, after, candidate = (original(k) for k in keys)
    m, post = (decode(b, ode.LIMITS) for b in (before,after))
    names, _, _, _ = ode._model(m)
    post_names, _, post_domains, _ = ode._model(post)
    require(post_names == names and all(a["unit"] == b["unit"] for a,b in zip(m["states"],post["states"],strict=True))
            and post["time_datum"] == m["time_datum"], "GUARDED_COORDINATES")
    event, preproof = _threshold_with_enclosure(before,traj,trajectory_request=initial,request=guard,expected_request_digest=q["guard"])
    ivp, target = decode(initial, ode.LIMITS), q["endpoint"]
    start, end = ode._bounds(ivp["horizon"])
    final = ode._q(q["final_time"])
    require(start <= final <= end, "GUARDED_FINAL_TIME")
    hybrid._fields(target, ("name","unit","maximum_absolute_error"))
    require(type(target["name"]) is str and target["name"] in names, "GUARDED_TARGET")
    index = names.index(target["name"])
    unit = unit_type(m["states"][index]["unit"])
    tol = ode._q(target["maximum_absolute_error"])
    require(unit_type(target["unit"]) == unit and tol >= 0, "GUARDED_TARGET")
    units = [unit_type(s["unit"]) for s in m["states"]]
    reset = q["reset"]
    hybrid._fields(reset, ("matrix","offset"))
    matrix = [hybrid._row(row,u,units) for row,u in zip(
        hybrid._list(reset["matrix"],len(units),"GUARDED_RESET_MATRIX"),units,strict=True)]
    offset = [hybrid._number(cell,u) for cell,u in zip(
        hybrid._list(reset["offset"],len(units),"GUARDED_RESET_OFFSET"),units,strict=True)]
    after_curve = decode(candidate, ode.LIMITS)
    hybrid._fields(after_curve, ("format","model","components"))
    require(after_curve["format"] == TRAJECTORY and after_curve["model"] == q["after_model"], "GUARDED_POST_TRAJECTORY")
    result = {"format":"scicert-guarded-transition-result/1","request":expected_request_digest,
              "originals":{k:q[k] for k in keys},"first_attainment":event,"endpoint":None,
              "time_unit":event["time_unit"],"time_datum":event["time_datum"],
              "single_transition_established":False,"empirical_qualification_established":False,"native_proof_established":False}
    if not event["all_trajectories_attain"]:
        return {**result,"status":"OPEN","reason":event["status"]}
    early, late = map(rational,event["first_attainment_interval"])
    if late > final:
        return {**result,"status":"OPEN","reason":"TRANSITION_NOT_GUARANTEED_BY_TARGET_TIME"}
    i = names.index(event["state"])
    low, high = ode._bounds(ivp["initial_intervals"][event["state"]])
    level = ode._q(event["threshold"])
    # Initial states on or beyond the guard may switch immediately without
    # being equal to the level. Use the full box in that case.
    from_outside = high < level if event["direction"] == "at-or-above" else low > level
    if early == late == start:
        left = [ode._bounds(ivp["initial_intervals"][name]) for name in names]
    else:
        left = _portion(m,decode(traj,ode.LIMITS)["components"],preproof,early,late,clip_stage=(i,level) if from_outside else None)
    right = hybrid._image(matrix,offset,left)
    first_elapsed, last_elapsed = final-late, final-early
    elapsed = [format_q(first_elapsed),format_q(last_elapsed)]
    result.update(transition_state_before=hybrid._pack(left),transition_state_after=hybrid._pack(right),
                  elapsed_time_at_target=elapsed,single_transition_established=True)
    if not all(a < lo and hi < b for (lo,hi),(a,b) in zip(right,post_domains,strict=True)):
        return {**result,"status":"OPEN","reason":"INCONCLUSIVE_POST_RESET_DOMAIN"}
    if last_elapsed == 0:
        require(q["elapsed_grids"] == [] and after_curve["components"] == [], "GUARDED_INSTANT_TARGET")
        lo,hi = right[index]
    else:
        initial_box = hybrid._feed_intervals(right)
        result["post_initial_enclosure"] = initial_box
        # A computable certified event bound need not have a short rational
        # representation. Use the adopted grid's outer horizon, then restrict it.
        grids = q["elapsed_grids"]
        require(type(grids) is list and len(grids) == len(names) and type(grids[0]) is dict and
                type(grids[0].get("knots")) is list and len(grids[0]["knots"]) >= 2, "GUARDED_ELAPSED_GRID")
        horizon = ode._q(grids[0]["knots"][-1])
        require(horizon >= last_elapsed, "GUARDED_ELAPSED_COVERAGE")
        lower = canonical({"format":ode.REQUEST,"model_digest":q["after_model"],"horizon":["0/1",format_q(horizon)],
                           "initial_intervals":dict(zip(names,initial_box,strict=True)),"component_grids":q["elapsed_grids"],
                           "endpoint":{"name":target["name"],"maximum_absolute_error":target["maximum_absolute_error"]}})
        witness = canonical({"format":ode.TRAJECTORY,"model_digest":q["after_model"],"request_digest":raw_digest(lower),
                             "interpolation":"continuous-linear-per-component","components":after_curve["components"]})
        post_proof = ode.verify_nonlinear_coupling(after,witness,request=lower,expected_request_digest=raw_digest(lower))
        result["post_enclosure_status"] = post_proof["status"]
        if not post_proof["continuous_enclosure_established"]:
            return {**result,"status":"OPEN","reason":post_proof["status"]}
        lo,hi = _portion(post,after_curve["components"],post_proof,first_elapsed,last_elapsed)[index]
    radius = (hi-lo)/2
    return {**result,"status":"ENCLOSURE_WITHIN_TOLERANCE" if radius <= tol else "ENCLOSURE_TOO_WIDE",
            "endpoint":{**target,"time":q["final_time"],"lower":format_q(lo),"upper":format_q(hi),
                        "center":format_q((lo+hi)/2),"absolute_error_upper":format_q(radius)}}
