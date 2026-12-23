"""Prepare the original measurable-law and complete-execution study contract."""

from collections.abc import Mapping

from ..core.budget import Budget
from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..core.measures import measure_type
from ..numerics.rational import format_q, rational
from .geolean_handoff_common import fields, original_reader, verify_source_index
from .statistical_procedures import contract

REQUEST = "scicert-original-statistical-study/1"
RESULT = "scicert-statistical-study-preparation/1"
INTAKES = ("GEOLEAN-IN-W44-A01", "GEOLEAN-IN-W44-A02")
RISK_CHANNELS = ("sampling", "numerical", "execution_failure", "selection")


def _q(value, budget):
    return budget.fraction(rational(value, min(256, budget.limits.input_integer_bits)))


def _parameter_witness(box, witness, budget):
    fields(box, ("format", "coordinates"), "STUDY_PARAMETER_SPACE")
    require(box["format"] == "scicert-real-parameter-box/1", "STUDY_PARAMETER_SPACE")
    coordinates = box["coordinates"]
    require(type(coordinates) is dict and len(coordinates) <= budget.limits.objects
            and all(coordinates), "STUDY_PARAMETER_SPACE")
    fields(witness, ("format", "parameter_space", "point"), "STUDY_NONEMPTY_WITNESS")
    require(witness["format"] == "scicert-real-parameter-witness/1", "STUDY_NONEMPTY_WITNESS")
    point = fields(witness["point"], coordinates, "STUDY_WITNESS_COORDINATES")
    for name, value in coordinates.items():
        coordinate = fields(value, ("lower", "upper"), "STUDY_PARAMETER_COORDINATE")
        lower, upper = (_q(coordinate[key], budget) for key in ("lower", "upper"))
        require(lower <= _q(point[name], budget) <= upper, "STUDY_NONEMPTY_WITNESS", name)
    return point


def _conditioning(value, law, analysis_law, material, document, budget):
    if value is None:
        return {"kind": "unconditional", "analysis_law": analysis_law}
    fields(value, ("event", "analysis_law", "positive_mass"), "STUDY_CONDITIONING")
    material(value["event"])
    material(value["analysis_law"])
    mass = fields(document(value["positive_mass"]), ("format", "law", "event", "lower"),
                  "STUDY_CONDITIONING_MASS")
    require(mass["format"] == "scicert-conditioning-mass-warrant/1"
            and mass["law"] == law and mass["event"] == value["event"], "STUDY_CONDITIONING_SCOPE")
    require(0 < _q(mass["lower"], budget) <= 1, "STUDY_CONDITIONING_MASS")
    return {"kind": "event-conditional", **value, "declared_mass_lower": mass["lower"]}


def _execution(value, material):
    fields(value, ("arithmetic", "input_contract", "enclosure", "failure", "stopping", "selection_family"),
           "STUDY_EXECUTION")
    require(value["arithmetic"] in ("exact-real-reference", "numerical-enclosure"), "STUDY_ARITHMETIC")
    material(value["input_contract"])
    numerical = value["arithmetic"] == "numerical-enclosure"
    require((value["enclosure"] is not None) == numerical, "STUDY_ENCLOSURE")
    if numerical:
        material(value["enclosure"])
    failure = fields(value["failure"], ("action", "fallback"), "STUDY_FAILURE")
    require(failure["action"] in ("charge-as-noncoverage", "publish-conservative-fallback"), "STUDY_FAILURE")
    fallback = failure["action"] == "publish-conservative-fallback"
    require((failure["fallback"] is not None) == fallback, "STUDY_FAILURE")
    if fallback:
        material(failure["fallback"])
    stopping = fields(value["stopping"], ("kind", "rule"), "STUDY_STOPPING")
    require(stopping["kind"] in ("fixed", "filtration-valid"), "STUDY_STOPPING")
    material(stopping["rule"])
    selection = value["selection_family"]
    require(type(selection) is list, "STUDY_SELECTION")
    pins = [material(row) for row in selection]
    require(len(set(pins)) == len(pins), "STUDY_SELECTION")


def _risk(value, scope, execution, document, budget):
    fields(value, (*RISK_CHANNELS, "maximum"), "STUDY_RISK")
    charges = {}
    for channel in RISK_CHANNELS:
        warrant = fields(document(value[channel]), ("format", "scope", "channel", "upper"),
                         "STUDY_RISK_WARRANT")
        require(warrant["format"] == "scicert-statistical-risk-warrant/1"
                and warrant["scope"] == scope and warrant["channel"] == channel, "STUDY_RISK_SCOPE", channel)
        upper = _q(warrant["upper"], budget)
        require(0 <= upper <= 1, "STUDY_RISK_RANGE", channel)
        charges[channel] = upper
    if not execution["selection_family"]:
        require(charges["selection"] == 0, "STUDY_SELECTION_RISK")
    if execution["arithmetic"] == "exact-real-reference":
        require(charges["numerical"] == 0, "STUDY_NUMERICAL_RISK")
    maximum = _q(value["maximum"], budget)
    total = budget.fraction(sum(charges.values()))
    require(total <= maximum <= 1, "STUDY_RISK_BUDGET")
    return charges, budget.fraction(1 - total)


def prepare_original_statistical_study(request_raw, *, adopted_request_sha256, originals, budget=None):
    """Bind the selected original inputs and prepare theorem obligations for this exact study."""
    budget = budget or Budget()
    require(type(request_raw) is bytes and isinstance(originals, Mapping), "STUDY_ORIGINALS")
    request = fields(decode(request_raw, budget.limits),
                     ("format", "law", "procedure", "execution", "conditioning", "risk"), "STUDY_REQUEST")
    request_pin = raw_digest(request_raw)
    require(request_pin == adopted_request_sha256 and request["format"] == REQUEST, "STUDY_REQUEST")
    read = original_reader(originals.__getitem__, frozenset((request_pin,)), prefix="STUDY")

    def material(index):
        return verify_source_index(index, read, budget, prefix="STUDY")

    def document(index):
        return decode(read(material(index)), budget.limits)

    law = fields(document(request["law"]), ("format", "sampling", "sample_space", "parameters",
                                           "nonempty_witness", "parameter_law", "observation", "target",
                                           "output_type"), "STUDY_LAW")
    require(law["format"] == "scicert-real-measurable-law/1" and law["sampling"] in ("actual", "hypothetical"),
            "STUDY_LAW")
    for role in ("sample_space", "parameter_law", "observation", "target"):
        material(law[role])
    measure_type(law["output_type"])
    witness = document(law["nonempty_witness"])
    point = _parameter_witness(document(law["parameters"]), witness, budget)
    require(witness["parameter_space"] == law["parameters"], "STUDY_WITNESS_SPACE")

    procedure = fields(document(request["procedure"]), ("method", "source", "theorem_profile", "output_type"),
                       "STUDY_PROCEDURE")
    require(procedure["method"] in contract()["methods"]
            and type(procedure["theorem_profile"]) is str and procedure["theorem_profile"], "STUDY_PROCEDURE")
    material(procedure["source"])
    require(measure_type(procedure["output_type"]) == measure_type(law["output_type"]), "STUDY_OUTPUT_TYPE")
    execution = document(request["execution"])
    _execution(execution, material)
    if procedure["method"] in ("filtration-sequential/v1", "measurable-joint-calibration/v1"):
        require(execution["stopping"]["kind"] == "filtration-valid", "STUDY_STOPPING")
    scope = {role: request[role] for role in ("law", "procedure", "execution", "conditioning")}
    conditioning = _conditioning(
        scope["conditioning"], scope["law"], law["parameter_law"], material, document, budget,
    )
    charges, coverage = _risk(request["risk"], scope, execution, document, budget)
    return {
        "format": RESULT, "status": "OPEN", "request_sha256": request_pin, "scope": scope,
        "parameter_point": point, "sampling": law["sampling"], "method": procedure["method"],
        "procedure_source": procedure["source"], "theorem_profile": procedure["theorem_profile"],
        "output_type": law["output_type"],
        "conditioning": conditioning, "execution": execution,
        "risk_warrants": {channel: request["risk"][channel] for channel in RISK_CHANNELS},
        "risk_charges": {channel: format_q(value) for channel, value in charges.items()},
        "coverage_lower_if_warranted": format_q(coverage), "formal_intakes": list(INTAKES),
        "remaining_premises": [
            "Interpret the same parameterized probability law and prove measurability of its observations, target and procedure.",
            "Prove positive mass and that the selected analysis law is the original law conditioned on the original event when conditioning is declared.",
            "Prove applicable numerical enclosures, terminal failure or fallback behavior, and stopping and selection validity for all admissible executions.",
        ],
        "kernel_checked": False, "coverage_established": False, "realized_target_membership_established": False,
    }
