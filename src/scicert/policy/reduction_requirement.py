"""Scientific use criterion for the trajectory error of a compartment reduction."""
from scicert.core.codec import canonical, decode
from scicert.core.budget import Limits
from scicert.core.errors import require
from scicert.numerics import compartment_memory
from scicert.numerics.rational import rational
from .gates import gate


METHOD = "source-compartment-memory-error/v1"
FORMAT = "scicert-compartment-reduction-use-criterion/1"
NATIVE_METHOD = "source-compartment-memory-error/strict-lean/v1"
NATIVE_FORMAT = "scicert-compartment-reduction-use-criterion/2"
METHODS = (METHOD, NATIVE_METHOD)
METRIC = "uniform-retained-inventory-error/v1"
PROFILE = "compartment_memory_reduction"
DOMAIN = "scicert-compartment-admissible-domain/1"
TARGET_FIELDS = {"claim","intended_use","target","quantity","retained","memory_steps","unit","window","time_unit",
                 "frame","time_datum","metric","maximum_absolute_error","time_support","input_support"}
COORDINATES = ("quantity","target","retained","memory_steps","unit","window","time_unit","time_datum","frame",
               "maximum_absolute_error","time_support","input_support")


def domain(report):
    """The parameter class to which this computed reduction error applies."""
    return {"format":DOMAIN, **{k:report[k] for k in ("model_digest","forcing_digest","window","time_datum","frame",
                                                     "input_support","time_support")}}


def validate_target(target):
    retained = target["retained"]
    require(type(retained) is list and retained and all(type(v) is str and v.strip() == v and v for v in retained)
            and len(set(retained)) == len(retained) and target["target"] in retained, "NUMERICAL_CRITERION_TARGET")
    require(type(target["memory_steps"]) is int and target["memory_steps"] >= 0 and target["metric"] == METRIC
            and target["time_support"] in ("grid-knots","continuous-with-linear-reconstruction") and
            target["input_support"] in ("cartesian-box","outer-bounds") and rational(target["maximum_absolute_error"]) >= 0,
            "NUMERICAL_CRITERION_METRIC")


def check_originals(request, originals):
    q = decode(request)
    require(type(q) is dict and q.get("format") == compartment_memory.REQUEST and
            all(type(q.get(k)) is str for k in ("model_digest","forcing_digest")), "NUMERICAL_CRITERION_REQUEST")
    require(originals.keys() == {q["model_digest"],q["forcing_digest"]}, "NUMERICAL_CRITERION_ROSTER")


def decision(report, target):
    require(all(canonical(report[k]) == canonical(target[k]) for k in COORDINATES), "NUMERICAL_CRITERION_TARGET")
    status = report["status"]
    bits = Limits().arithmetic_bits
    bound, permitted = rational(report["maximum_error_upper"], bits), rational(target["maximum_absolute_error"])
    witnessed = report["maximum_witnessed_error_lower"]
    if status == "BOUND_VERIFIED":
        require(0 <= bound <= permitted, "NUMERICAL_CRITERION_RESULT")
        result = gate("candidate", "SATISFIED", "The reduction error stays within the adopted tolerance over the requested time support")
    elif status == "WITNESSED_TOLERANCE_VIOLATION":
        require(report["input_support"] == "cartesian-box" and witnessed is not None and
                permitted < rational(witnessed,bits) <= bound, "NUMERICAL_CRITERION_RESULT")
        result = gate("candidate", "VIOLATED", "An admissible initial inventory and forcing history exceed the adopted tolerance")
    else:
        require(status == "BOUND_TOO_WIDE" and bound > permitted, "NUMERICAL_CRITERION_RESULT")
        result = gate("candidate", "UNRESOLVED", "The certified upper bound exceeds the tolerance and no admissible violation is established")
    details = {k:report[k] for k in ("maximum_error_upper","maximum_witnessed_error_lower","witness_input",
                                         "time_support","input_support","continuous_time_checked","nonnegative_full_and_reduced",
                                         "internally_conservative","physical_joint_attainability_established")}
    return result, {**details, "domain":domain(report)}
