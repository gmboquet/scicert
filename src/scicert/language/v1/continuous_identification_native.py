"""Check a continuous study's original responses, dependencies and target projection."""
from pathlib import Path

from scicert.core import wire_document_native
from scicert.core.codec import raw_digest
from scicert.core.errors import require
from scicert.core.lean_source import kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import affine_feasibility_native as feasibility, affine_projection_native as projection
from scicert.evidence import affine_worlds, continuous_forward_worlds, finite_world_measurements, forward_worlds, measurement_context
from scicert.numerics import affine_projection, closed_intervals, continuous_forward
from scicert.packages import measurement_inference

from . import forward_identification_native as forward
from . import joint_identification_native as joint

ORIGINALS = "SciCert.Statistics.ContinuousForwardOriginals"


def model_axes(axes):
    require(axes[-1:] == (continuous_forward.TARGET_REMAINDER,), "CONTINUOUS_PUBLISHED_AXES")
    return axes[:-1]


def _detail(response, nominal, channels, budget):
    keys = {"age_bounds", "reduction_error", "structural_error"}
    if channels:
        keys.update(("reading_age_bounds", "reading_bounds"))
    require(type(response) is dict and response.keys() == keys, "CONTINUOUS_PUBLISHED_UNCERTAINTY")
    def q(value):
        return feasibility._rational(value, budget)

    def pair(key):
        return ",".join(map(q, closed_intervals.components([response[key]])[0]))

    base, coefs = nominal
    errors = ",".join(q(closed_intervals.endpoint(response[k])) for k in ("reduction_error", "structural_error"))
    measured = f"some ({pair('reading_age_bounds')},{pair('reading_bounds')})" if channels else "none"
    return f"⟨{q(base)},{feasibility._numbers(coefs, budget)},{pair('age_bounds')},{errors},{measured}⟩"


def render_details(lines, audits, finding, worlds, axes, ids, channels, inventories, observed, simulated, outer, budget):
    details = finding["uncertainty_dependencies"]
    require(type(details) is dict and details.keys() == set(ids)
            and finding["result_kind"] == ("outer-enclosure" if outer else "exact-attainable-set"),
            "CONTINUOUS_PUBLISHED_UNCERTAINTY")
    expected = []
    for w, world in zip(ids, worlds, strict=True):
        record = details[w]
        require(type(record) is dict and record.keys() == {"target", "channels"}
                and type(record["channels"]) is dict and record["channels"].keys() == set(channels),
                "CONTINUOUS_PUBLISHED_UNCERTAINTY")
        offset, coefficients = world["objective"]
        target = _detail(record["target"], (offset, coefficients[:-1]), False, budget)
        responses = []
        for channel in channels:
            response = finding["simulated_channels"][w][channel]
            require(type(response) is dict and response.keys() == {"constant", "coefficients"},
                    "CONTINUOUS_PUBLISHED_RESPONSE")
            values = forward._coordinates(response["coefficients"], (*axes, continuous_forward.TARGET_REMAINDER))
            require(values[-1] == 0, "CONTINUOUS_PUBLISHED_RESPONSE")
            nominal = closed_intervals.endpoint(response["constant"]), values[:-1]
            responses.append(_detail(record["channels"][channel], nominal, True, budget))
        expected.append(f"({target},{joint._list(responses)})")
    details_match = f"fullStudy.map {ORIGINALS}.Study.details = some {joint._list(expected)}"
    result_kind = f"checkedOriginals.map {ORIGINALS}.CheckedStudy.allExact = some {str(not outer).lower()}"
    lines.extend([
        f"def checked (m : Value) (os ss : List (String × Value)) (r : Value) := {ORIGINALS}.reconstructStudy "
        "m os ss r "
        f"{joint._string(finding['model_digest'])} {joint._string(finding['target_id'])} {inventories}",
        f"def checkedOriginals := checked modelValue {observed} {simulated} requestValue",
        f"def fullStudy := checkedOriginals.map {ORIGINALS}.CheckedStudy.summary",
        "def recovered := checkedOriginals.map (fun s => s.summary.projection)",
        f"abbrev worldAttains := {ORIGINALS}.worldAttains (n := {len(axes) + 1})",
        f"abbrev possible := {ORIGINALS}.projectedPossible (n := {len(axes)})",
        f"theorem original_details : {details_match} := " + kernel_decision(details_match, "CONTINUOUS_ORIGINAL_DETAILS"),
        f"theorem original_result_kind : {result_kind} := " + kernel_decision(result_kind, "CONTINUOUS_ORIGINAL_RESULT_KIND"),
        "#print axioms original_details",
        "#print axioms original_result_kind",
    ])
    audits.extend(f"{forward.NAMESPACE}.{name}" for name in ("original_details", "original_result_kind"))


def render_claim(lines, audits, observed, simulated, obs_proof, sim_proof, outer):
    theorem = "original_target_enclosure" if outer else "original_target_set"
    relation = "→" if outer else "↔"
    covers = projection.MODULE + ".covers"
    lines.extend([
        f"theorem {theorem} : ∃ m r os ss, Grammar.ByteDocument modelBytes m ∧",
        "    Grammar.ByteDocument requestBytes r ∧ documentsMatch observations os ∧ documentsMatch simulations ss ∧",
        "    ∀ y : ℝ,",
        f"      ({ORIGINALS}.referencePossible false y (checked m os ss r) {relation} {covers} y posteriorSet) ∧",
        f"      ({ORIGINALS}.referencePossible true y (checked m os ss r) {relation} {covers} y priorSet) := by",
        f"  refine ⟨modelValue,requestValue,{observed},{simulated},modelValid,requestValid,?_,?_,?_⟩",
        "  · " + obs_proof,
        "  · " + sim_proof,
        "  · intro y",
        f"    have posterior : possible false y recovered ↔ {covers} y posteriorSet := by",
        "      rw [original_systems]",
        "      exact posteriorProjection y",
        f"    have prior : possible true y recovered ↔ {covers} y priorSet := by",
        "      rw [original_systems]",
        "      exact priorProjection y",
    ])
    if outer:
        lines.extend([
            f"    exact ⟨fun h => posterior.mp ({ORIGINALS}.reference_possible_enclosed checkedOriginals false y h),",
            f"      fun h => prior.mp ({ORIGINALS}.reference_possible_enclosed checkedOriginals true y h)⟩",
        ])
    else:
        lines.extend([
            f"    exact ⟨({ORIGINALS}.exact_reference_possible_iff checkedOriginals false y original_result_kind).trans posterior,",
            f"      ({ORIGINALS}.exact_reference_possible_iff checkedOriginals true y original_result_kind).trans prior⟩",
        ])
    lines.append(f"#print axioms {theorem}")
    audits.append(f"{forward.NAMESPACE}.{theorem}")


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock):
    modules = [*joint.WIRE, wire_document_native.MODULE, *joint.MEASURES, feasibility.MODULE,
               joint.ORIGINALS, ORIGINALS, projection.MODULE]
    methods = [wire_document_native.METHOD, *feasibility.METHODS, *projection.METHODS,
               projection.MODULE + ".covers_normalize",
               *(f"{ORIGINALS}.{name}" for name in ("reconstruct_sound", "reference_possible_enclosed",
                                                     "exact_reference_possible_iff"))]
    helpers = [Path(m.__file__) for m in (joint, forward, measurement_inference, finite_world_measurements,
               measurement_context, forward_worlds, continuous_forward_worlds, continuous_forward, affine_worlds,
               affine_projection, closed_intervals, feasibility, projection, wire_document_native)]
    native = check_owned_source(installation, modules, methods, audits, code, proof_path, budget,
                                helpers=[Path(__file__), *helpers], source_limit=budget.limits.bytes)
    exact = finding["result_kind"] == "exact-attainable-set"
    return {
        "format": "scicert-native-continuous-identification/1", "binding": binding, "source_sha256": raw_digest(source),
        "module_lock_sha256": lock, "adopted_request_sha256": adopted_digest, "finding": finding,
        "original_measurement_rows_kernel_checked": True, "real_nuisance_feasibility_kernel_checked": True,
        "continuous_responses_kernel_checked": True, "published_responses_kernel_checked": True,
        "published_dependencies_kernel_checked": True, "affine_projection_kernel_checked": True,
        "prior_target_set_kernel_checked": exact, "identified_target_set_kernel_checked": exact,
        "target_enclosure_kernel_checked": not exact,
        "published_witness_binding": "host ordered-coordinate comparison to kernel-checked vectors",
        "minimal_exclusion_selection": "host subset feasibility checks", "digest_computation": "host SHA-256",
        "source_binding": "host scientific language admission", "independent_acquisition_established": False,
        "scientific_qualification_established": False, "native": native,
    }
