"""Bind a fixed product-Bernoulli proof export to its independently selected source."""

from ..api import verify
from ..core.budget import Budget
from ..core.codec import decode, digest, raw_digest
from ..core.errors import require
from ..core.graph import ObjectGraph
from ..core.lean_audit import ALLOWED
from ..core.measures import q
from ..core.schema import validate_bundle
from ..core.statements import object_arg, quantity_arg, statement
from ..numerics.exp_witness import exp_lower, hoeffding_exponent
from ..numerics.rational import format_q
from .geolean_handoff_common import fields
from ..core.codec import decode_proof_report


REQUEST = "scicert-bounded-mean-selection/1"
FORMAL_REPORT = "geolean-w11-bounded-mean-handoff/1"
FORMAL_TASK = "GL-W11-A01-HANDOFF"
INTAKE_TASK = "GEOLEAN-IN-W11-A01"
RULE = "bounded-mean/v1"
DECLARATIONS = (
    "GeoLean.Procedure.mean_coverage",
    "GeoLean.Scientific.Methods.certifyMethodRoot_sound",
    "GeoLean.Scientific.Predicates.MeanTailCompatible.sound",
    "GeoLean.Scientific.Roots.scientificRoot_original_bytes",
    "GeoLean.Scientific.Roots.scientificRoot_without_assumptions",
)


def _resolve(graph, ref, kind):
    require(ref["kind"] == kind, "BOUNDED_MEAN_REFERENCE")
    return graph.resolve(ref)


def _selected_claim(bundle, root, budget):
    require(root in bundle["roots"], "BOUNDED_MEAN_ROOT")
    graph = ObjectGraph(bundle, budget)
    graph.order(root)
    certificate = _resolve(graph, root, "certificate")
    require(certificate["rule"] == RULE, "BOUNDED_MEAN_RULE")
    witness = certificate["witness"]
    experiment_ref, procedure_ref = witness["experiment"], witness["procedure"]
    experiment = _resolve(graph, experiment_ref, "experiment")
    procedure = _resolve(graph, procedure_ref, "procedure")
    model_ref = experiment["model"]
    model = _resolve(graph, model_ref, "model")
    bits = experiment["support"]
    require(experiment["family"] == "bernoulli-product/v1"
            and bits == [0, 1] and all(type(value) is int for value in bits)
            and experiment["conditioning"] == "unconditional"
            and experiment["parameter_range"] == {"lower": "0/1", "upper": "1/1"}
            and model["input_support"] == ["0/1", "1/1"]
            and procedure["experiment"] == experiment_ref
            and procedure["allowed_information"] == ["Observed:" + experiment["information_id"]],
            "BOUNDED_MEAN_PROCEDURE")

    enclosure_ref, tail_ref = witness["pointwise_enclosure"], witness["tail"]
    enclosure = _resolve(graph, enclosure_ref, "certificate")
    tail = _resolve(graph, tail_ref, "certificate")
    required_premises = {enclosure_ref["digest"], tail_ref["digest"]}
    require(enclosure["rule"] == "bernoulli-enclosure/v1" and tail["rule"] == "exp-lower/v1"
            and {ref["digest"] for ref in certificate["premises"]} == required_premises
            and len(certificate["premises"]) == 2 and not tail["premises"], "BOUNDED_MEAN_PREMISES")
    enclosed = enclosure["witness"]
    require(enclosed["model"] == model_ref and enclosed["candidate_coefficient"] == procedure["candidate_coefficient"]
            and 0 <= q(enclosed["error_upper"], budget) <= q(procedure["numerical_bound"], budget),
            "BOUNDED_MEAN_ENCLOSURE")

    support = model["output_range"]
    start, finish = (q(support[key], budget) for key in ("lower", "upper"))
    count = experiment["sample_count"]
    radius, risk = (q(procedure[key], budget) for key in ("radius", "failure_upper"))
    require(type(count) is int and count > 0 and start < finish and start <= 0 <= finish
            and radius >= 0 and 0 < risk < 1, "BOUNDED_MEAN_PARAMETERS")
    original_tail = tail["witness"]
    argument, lower = (q(original_tail[key], budget) for key in ("argument", "lower"))
    required_argument = hoeffding_exponent(count, budget.fraction(finish - start), radius, budget)
    required_lower = budget.fraction(2 / risk)
    require(argument == required_argument and lower >= required_lower, "BOUNDED_MEAN_TAIL")
    exp_lower(argument, original_tail["degree"], lower, budget)
    tail_statement = statement("exp_lower/v1", quantity_arg(argument), quantity_arg(lower))
    require(_resolve(graph, tail["conclusion"], "statement") == tail_statement, "BOUNDED_MEAN_STATEMENT")

    expected = statement("mean_coverage/v1", object_arg(experiment_ref), object_arg(procedure_ref))
    require(_resolve(graph, certificate["conclusion"], "statement") == expected, "BOUNDED_MEAN_STATEMENT")
    arithmetic = {"count": count, "support": support, "radius": procedure["radius"],
                  "risk": procedure["failure_upper"], "tail": original_tail}
    return {
        "root": root, "statement": expected, "conclusion": certificate["conclusion"]["digest"],
        "experiment": experiment_ref, "procedure": procedure_ref, "model": model_ref,
        "arithmetic": arithmetic, "argument_required": format_q(required_argument),
        "lower_required": format_q(required_lower),
    }


def _compare_formal_report(report, request, selected):
    code = "BOUNDED_MEAN_FORMAL_REPORT"
    require(type(report) is dict and report.get("format") == FORMAL_REPORT
            and report.get("task") == FORMAL_TASK and report.get("consumer_task") == INTAKE_TASK, code)
    audits = report.get("named_axiom_audit")
    require(type(audits) is dict and type(audits.get("exported")) is dict, code)
    for declaration in DECLARATIONS:
        audit = audits["exported"].get(declaration)
        require(type(audit) is dict and audit.get("printed") is True and audit.get("passed") is True
                and type(audit.get("axioms")) is list
                and all(type(name) is str and name in ALLOWED for name in audit["axioms"]), code)
    run = report.get("actual_replay_outcome")
    require(type(run) is dict and type(run.get("cases")) is dict, code)
    case_name = request["formal_case"]
    require(type(case_name) is str and case_name in run["cases"], code)
    case = run["cases"][case_name]
    require(type(case) is dict and type(case.get("arithmetic")) is dict and type(case.get("mean_proof")) is dict, code)
    arithmetic, proof = case["arithmetic"], case["mean_proof"]
    require(proof.get("packet_sha256") == request["bundle_sha256"] and proof.get("root") == selected["root"]
            and proof.get("rule") == RULE and proof.get("statement") == selected["statement"]
            and proof.get("accepted") is True and proof.get("assumptions") == [], code)
    require(arithmetic.get("failed_tail_checks") == []
            and all(arithmetic.get(key) == value for key, value in selected["arithmetic"].items())
            and arithmetic.get("argument_required") in (selected["argument_required"],
                                                       selected["argument_required"].removesuffix("/1"))
            and arithmetic.get("lower_required") in (selected["lower_required"],
                                                    selected["lower_required"].removesuffix("/1")), code)


def prepare_original_bounded_mean(request_raw, bundle_raw, formal_raw, *, adopted_digest, budget=None):
    """Prepare root and source correspondence for a separately adopted GeoLean report."""
    budget = budget or Budget()
    limits = budget.limits
    sources = (request_raw, bundle_raw, formal_raw)
    require(all(type(raw) is bytes for raw in sources), "BOUNDED_MEAN_BYTES")
    require(sum(map(len, sources)) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, "BOUNDED_MEAN_SELECTION")
    request = fields(decode(request_raw, limits),
                     ("format", "bundle_sha256", "formal_sha256", "root", "formal_case"),
                     "BOUNDED_MEAN_SELECTION")
    require(request["format"] == REQUEST and request["bundle_sha256"] == raw_digest(bundle_raw)
            and request["formal_sha256"] == raw_digest(formal_raw), "BOUNDED_MEAN_ORIGINALS")
    bundle = validate_bundle(decode(bundle_raw, limits))
    selected = _selected_claim(bundle, request["root"], budget)
    # The pinned producer report includes Unicode Lean signatures and diagnostics.
    _compare_formal_report(decode_proof_report(formal_raw, limits), request, selected)
    return {**selected, "request_sha256": adopted_digest, "bundle_sha256": request["bundle_sha256"],
            "bundle_digest": digest(bundle, limits), "formal_sha256": request["formal_sha256"],
            "formal_case": request["formal_case"], "formal_intake": INTAKE_TASK,
            "reported_declarations": list(DECLARATIONS)}


def verify_original_bounded_mean(request_raw, bundle_raw, formal_raw, *, adopted_digest,
                                 proof_backend, budget=None):
    """Compare the strict public receipt for the original bytes with the selected claim."""
    budget = budget or Budget()
    selected = prepare_original_bounded_mean(request_raw, bundle_raw, formal_raw,
                                             adopted_digest=adopted_digest, budget=budget)
    receipt = verify(bundle_raw, backend="strict-lean", proof_backend=proof_backend, limits=budget.limits)
    code = "BOUNDED_MEAN_PUBLIC_RECEIPT"
    require(receipt.get("backend") == "strict-lean" and receipt.get("bundle_digest") == selected["bundle_digest"], code)
    matches = [row for row in receipt.get("roots", []) if row["root"] == selected["root"]]
    require(len(matches) == 1, code)
    match = matches[0]
    require(match["status"] == "ACCEPTED" and match["kernel_checked"] is True
            and match["conclusion"] == selected["conclusion"] and match["assumptions"] == []
            and match["authority"] == "mathematical"
            and match["experiment_scopes"] == [selected["experiment"]["digest"]], code)
    details = match["details"]
    require(details.get("procedure") == selected["procedure"] and details.get("target") == selected["model"]
            and details.get("delta") == selected["arithmetic"]["risk"], code)
    return {**selected, "public_receipt": receipt}
