"""Compare a measurement with an enclosed PDE exposure mean, keeping two error sources separate."""
from collections.abc import Mapping
from fractions import Fraction

from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.core.measures import unit
from scicert.numerics.rational import format_q, rational
from scicert.numerics.rectangular_coupling import verify_rectangular_coupling
from . import grid_observation as grid
from . import vector_observations as vec

REQUEST = "scicert-continuum-observation-request/1"
LAW = "scicert-exposure-measurement-error/1"
ASSUMPTIONS = ["fixed-model-and-exposure-before-measurement","mean-zero-measurement-error-under-model",
               "declared-variance-is-an-upper-bound"]
ORIGINALS = ("model","data","trajectory","enclosure_request","observation","error_law")


def compare_continuum_observation(request, *, adopted_digest, attachments):
    require(type(request) is bytes and raw_digest(request) == adopted_digest and isinstance(attachments,Mapping),
            "CONTINUUM_OBSERVATION_BINDING")
    q = decode(request,vec.LIMITS)
    vec._fields(q, ("format",*ORIGINALS,"case","field","quantity","target","chart","support","risk","fit_inputs"),
                "CONTINUUM_OBSERVATION_REQUEST")
    require(q["format"] == REQUEST, "CONTINUUM_OBSERVATION_REQUEST")
    for k in ("case","field","quantity","target"):
        vec._label(q[k])
    risk = vec._number(q["risk"])
    require(0 < risk < 1,"CONTINUUM_OBSERVATION_RISK")
    seen = set()
    def original(key):
        vec._digest(key)
        raw = attachments.get(key)
        require(type(raw) is bytes and 0 < len(raw) <= 16_000_000 and raw_digest(raw)==key,"CONTINUUM_OBSERVATION_ORIGINAL")
        seen.add(key)
        return raw
    m,d,w,e,o,law = (original(q[k]) for k in ORIGINALS)
    spec = decode(e,vec.LIMITS)
    target = spec.get("target") if type(spec) is dict else None
    require(type(target) is dict and target.get("operation")=="area_time_mean" and target.get("field")==q["field"],
            "CONTINUUM_OBSERVATION_FUNCTIONAL")
    chart,_,_ = unit(q["chart"])
    # A field here is a signed SI difference, with no nominal affine origin in the PDE.
    require(chart[0]=="difference" and list(chart[1])==target.get("unit"),"CONTINUUM_OBSERVATION_FIELD_CHART")
    frame = q["support"]
    grid._box(frame)
    require(frame["axes"] == ["x","y"] and frame["bounds"][0]+frame["bounds"][1] == target.get("space")
            and frame["interval"] == target.get("time"), "CONTINUUM_OBSERVATION_FOOTPRINT")
    report = verify_rectangular_coupling(m,w,data=d,request=e,expected_request_digest=q["enclosure_request"])
    require(frame["frame"] == report["space_datum"] and frame["time_datum"] == report["time_datum"],
            "CONTINUUM_OBSERVATION_DATUM")
    observed, law = (decode(b,vec.LIMITS) for b in (o,law))
    vec._fields(observed, ("format","case","target","quantity","support","chart","value","partition","acquisition","upstream"),
                "CONTINUUM_OBSERVATION_RECORD")
    require(observed["format"] == grid.OBSERVATION and observed["partition"] == "validation" and
            all(vec._same(observed[k],q[k]) for k in ("case","target","quantity","support")),
            "CONTINUUM_OBSERVATION_RECORD")
    vec._label(observed["acquisition"])
    obs_chart,scale,offset = unit(observed["chart"])
    require(obs_chart == chart,"CONTINUUM_OBSERVATION_FIELD_CHART")
    reading = vec._number(observed["value"])*scale+offset
    vec._fields(law, ("format","case","target","support","chart","variance_upper","assumptions","estimation_inputs"),
                "CONTINUUM_OBSERVATION_LAW")
    require(law["format"]==LAW and law["assumptions"]==ASSUMPTIONS and law["chart"]==observed["chart"] and
            all(vec._same(law[k],q[k]) for k in ("case","target","support")), "CONTINUUM_OBSERVATION_LAW")
    variance = vec._number(law["variance_upper"])*scale**2
    require(variance >= 0,"CONTINUUM_OBSERVATION_VARIANCE")
    sources = {q["observation"],*vec._fit_inputs(observed["upstream"])}
    prior = {q[k] for k in ORIGINALS if k!="observation"} | set(vec._fit_inputs(q["fit_inputs"])) | set(vec._fit_inputs(law["estimation_inputs"]))
    require(prior.isdisjoint(sources),"CONTINUUM_OBSERVATION_DECLARED_LEAKAGE")
    for key in (prior|sources)-seen:
        original(key)
    result = {"format":"scicert-continuum-observation-result/1","request":adopted_digest,"target":q["target"],
              "field":q["field"],"quantity":q["quantity"],"support":frame,"case":q["case"],
              "status":"OPEN","enclosure":report,"originals":sorted(seen),"risk":q["risk"],
              "observed_reference_value":format_q(reading),"measurement_variance_upper_reference":format_q(variance),
              "reference_dimension":list(chart[1]),"measurement_error_assumptions":ASSUMPTIONS.copy(),
              "partition_custody_independently_verified":False,"field_to_quantity_mapping_independently_verified":False,
              "empirical_qualification_established":False,"native_proof_established":False}
    if not report["continuum_enclosure_established"]:
        return {**result,"reason":report["status"],"minimum_absolute_discrepancy":None,"tail_probability_upper":None}
    lo,hi=(rational(report["quantity"][k]) for k in ("lower","upper"))
    distance = max(lo-reading,reading-hi,Fraction())
    # H0 puts the unknown noiseless mean somewhere in [lo,hi]. Distance to
    # the full interval is never larger than the measurement error under H0.
    tail = min(Fraction(1), variance/distance**2) if distance else Fraction(1)
    return {**result,"status":"INCOMPATIBLE_AT_DECLARED_RISK" if tail<=risk else "NOT_REJECTED_AT_DECLARED_RISK",
            "minimum_absolute_discrepancy":format_q(distance),"tail_probability_upper":format_q(tail)}


def continuum_feedback_packet(request, result):
    """Identify the comparison the evaluator reviewed, including its numerical and statistical result."""
    return canonical({"format":"scicert-continuum-observation-feedback/1",
                      "request":raw_digest(request), "comparison":raw_digest(canonical(result))})


def verify_protected_continuum_observation(request, *, adopted_digest, attachments, ledger, exposure,
                                          generation, checkpoint, trust, now, max_age):
    """Recompute the exposure comparison and authenticate its original holdout and evaluator decision."""
    from scicert.campaign.validation_protocol import _confirmation_records

    result = compare_continuum_observation(request, adopted_digest=adopted_digest, attachments=attachments)
    plan = decode(request, vec.LIMITS)
    require(checkpoint == plan["model"], "CONTINUUM_OBSERVATION_CHECKPOINT")
    source = plan["observation"]
    acquisition = {source, *decode(attachments[source], vec.LIMITS)["upstream"]}
    packet = raw_digest(continuum_feedback_packet(request, result))
    inputs = set(result["originals"])
    support = result["support"]
    dependencies = inputs | {adopted_digest, packet, checkpoint, generation, support["frame"], support["time_datum"]}
    custody = _confirmation_records(ledger=ledger, trust=trust, now=now, max_age=max_age,
        sources={source}, exposures={source:exposure}, dependencies=dependencies, suite=adopted_digest,
        packet_id=packet, checkpoint=checkpoint, generation=generation, separate_inputs=inputs-acquisition,
        acquisition_families={source:acquisition})
    return {**result, **custody, "partition_custody_independently_verified":True,
            "prospective_adoption_independently_verified":True,
            "adoption_scope":"before locally recorded managed access"}
