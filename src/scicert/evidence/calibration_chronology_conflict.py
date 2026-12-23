"""Check whether original readings can share a registered calibrated chronology."""
from ..core.codec import canonical, raw_digest
from ..core.errors import VerificationError, require
from . import calibration_chronology_posterior as chronology, calibration_mixture_posterior as mixture
from . import finite_world_measurements as model


REQUEST = "scicert-joint-calibration-chronology-conflict-request/1"
RESULT = "scicert-joint-calibration-chronology-conflict-result/1"
METHOD = "common-joint-prior-positive-evidence-and-single-reading-omissions/v1"
BINDING = "JOINT_CHRONOLOGY_CONFLICT_BINDING"
_STUDY_FIELDS = ("format", "protocol_digest", "target_id", "steps", "law", "joint_priors", "event",
                 "withheld_channels", "chronology", "prior_family")
_SHARED = ("originals", "physical_model", "common_target", "common_measurements", "calibrations", "worlds",
           "calibration_chains", "calibration_chains_by_calibration", "chronology", "chronology_modes", "steps", "event",
           "law", "prior_family")


def requests(value, question, budget):
    model._fields(question, ("format", "study", "readings"))
    require(question["format"] == REQUEST, BINDING)
    study, readings = question["study"], question["readings"]
    model._fields(study, _STUDY_FIELDS)
    require(study["format"] == mixture.CHRONOLOGY_REQUEST and study["law"] == chronology.LAW
            and study["prior_family"] == mixture.PRIOR_FAMILY
            and all(study[k] == value[k] for k in ("protocol_digest", "target_id")), BINDING)
    held = study["withheld_channels"]
    require(type(readings) is list and 2 <= len(readings) <= 64 and all(map(model._name, readings))
            and readings == sorted(set(readings)) and type(held) is list and len(held) <= 64
            and all(map(model._name, held)) and len(held) == len(set(held)) and set(readings).isdisjoint(held), BINDING)
    omissions = {name: canonical({**study, "withheld_channels": sorted([*held, name])}, budget.limits) for name in readings}
    return canonical(study, budget.limits), omissions


def support(finding):
    if finding["family_status"] == "zero-evidence":
        return "zero-evidence"
    if finding["family_result_kind"] == "outer-enclosure":
        return "positive-evidence"
    return "unresolved"


def classify(full, omissions):
    if full == "positive-evidence":
        return "compatible"
    if full == "zero-evidence":
        if "zero-evidence" in omissions:
            return "nonminimal-conflict"
        if all(s == "positive-evidence" for s in omissions):
            return "minimal-conflict"
    return "unresolved"


def evaluate(value, store, request, question, budget, *, materials=None):
    raw, omissions = requests(value, question, budget)
    readings = question["readings"]
    result = {"format": RESULT, "protocol_digest": value["protocol_digest"], "target_id": value["target_id"],
              "request_sha256": raw_digest(request), "method": METHOD, "status": "OPEN", "result_kind": "unresolved",
              "readings": readings, "originals": [], "fit": None, "omissions": {},
              "empirical_prior_or_likelihood_validity_established": False, "training_reward_eligible": False,
              "kernel_checked": False}
    full, size, completed = None, 0, []
    try:
        for omitted, child_request in ((None, raw), *omissions.items()):
            children = {} if materials is not None else None
            finding = mixture.evaluate_source(value, store, child_request, budget=budget, findings=children)
            result["originals"] = sorted(set(result["originals"]) | set(finding["originals"]))
            require(finding["format"] == mixture.CHRONOLOGY_RESULT and finding["request_sha256"] == raw_digest(child_request),
                    BINDING)
            if "diagnostic" in finding:
                error = finding["diagnostic"]
                raise VerificationError(error["code"], error["message"], error["path"])
            held = question["study"]["withheld_channels"]
            require(finding["withheld_channels"] == (held if omitted is None else sorted([*held, omitted]))
                    and set(readings) | set(held) == finding["common_measurements"].keys(), BINDING)
            encoded = canonical(finding, budget.limits)
            size += len(encoded)
            require(size <= budget.limits.bytes, "BYTE_LIMIT", "Combined original reading-omission findings")
            summary = {"request_sha256": finding["request_sha256"], "finding_sha256": raw_digest(encoded),
                       "evidence": finding["family_evidence"], "fit_status": support(finding),
                       "generator_evidence": {name: row["evidence"] for name, row in finding["family_generators"].items()}}
            if omitted is None:
                full = finding
                result["fit"] = summary
                result.update({k: finding[k] for k in _SHARED if k in finding})
            else:
                require(all(finding.get(k) == full.get(k) for k in _SHARED), BINDING)
                result["omissions"][omitted] = summary
            if materials is not None:
                completed.append((omitted, child_request, finding, children))
        status = classify(result["fit"]["fit_status"], [r["fit_status"] for r in result["omissions"].values()])
        result.update(result_kind=status, reading_conflict={"status": status, "readings": readings})
        canonical(result, budget.limits)
        if materials is not None:
            materials.extend(completed)
        return result
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        return {**result, "status": error.status, "result_kind": "unresolved", "diagnostic": error.diagnostic(),
                "reading_conflict": {"status": "unresolved", "readings": readings}}
