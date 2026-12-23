"""Preserve the uncertainty budget on the exact declared observation support."""

from fractions import Fraction as Q

from .compiler import digest
from .exact_wire import format_rational as wire, parse_rational as read
from .modules import _expression_path
from .scientific_refinement import AXES
from .scientific_schedule import wire_bounds
from .scientific_support import elements, fields, label, need

FORMAT = "scicert-observable-uncertainty-budget/1"
NUMERICAL = {"integration": "temporal", "iteration": "algebraic",
             "roundoff": "arithmetic", "within_step_projection": "within_step_projection"}
OPEN_REASONS = {
    "decoding": "OPEN_INPUT_REPRESENTATION_IMAGE",
    "forcing": "OPEN_AUTHORIZED_FORCING_IMAGE",
    "initial": "OPEN_MEASURED_INITIAL_STATE_IMAGE",
    "boundary": "OPEN_BOUNDARY_MODE_IMAGE",
    "parameter": "OPEN_JOINT_PARAMETER_IMAGE",
    "reduction": "OPEN_PHYSICAL_REDUCTION",
    "closure": "OPEN_CONSTITUTIVE_DISCREPANCY",
    "instrument": "OPEN_INDEPENDENT_OBSERVATION_IMAGE",
    "threshold": "OPEN_DECISION_THRESHOLD",
}
COLLECTIONS = {
    "forecast": ["integration", "iteration", "roundoff", "spatial", "within_step_projection", "publication",
                 "decoding", "forcing", "initial", "boundary", "parameter", "reduction", "closure"],
    "reference": ["instrument"],
    "decision": ["threshold"],
}


def _term(category, status, bounds, *, evidence=None):
    return {"category": category, "status": status, "bounds_si": bounds, "evidence": evidence}


def _numeric(axis, target, study):
    if not study or not isinstance(study["series"], list):
        return None
    entry = next((row for row in study["series"] if row["subject"]["axis"] == axis), None)
    if entry is None:
        return None
    draft = next((row for row in entry["subject"]["outputs"] if row["observation"] == target["observation"]), None)
    if draft is None:
        return None
    stages = entry["result"]["levels"]
    if not stages:
        return None
    current = stages[-1]
    measurement = current.get("outputs", {}).get(draft["identity"], {})
    approach = {"status": "OPEN_SELECTED_NUMERICAL_LEVEL", "refinement": entry["subject"]["identity"],
                "selected_settings": current["settings"], "planned_level_count": len(stages),
                "reserved_work": entry["subject"]["reserved_work"],
                "recorded_work": sum(level.get("work_used", 0) for level in stages),
                "reason": measurement.get("reason", current.get("status")), "enclosure_si": None,
                "remaining_declared_levels": 0}
    if measurement.get("status") != "CONDITIONAL_SOURCE_MEAN_ENCLOSURE":
        return approach
    published = measurement["enclosure_si"]
    numeric = measurement.get("numerical_enclosure_si", published)
    centre = read(measurement["centre_si"])
    low, high = map(read, numeric)
    scale = measurement["error_terms_si"]
    radius_terms = {kind: read(scale[name]) for kind, name in NUMERICAL.items()}
    radius = sum(radius_terms.values(), Q(0))
    if (low, high) != (centre - radius, centre + radius) or any(term < 0 for term in radius_terms.values()):
        return {**approach, "reason": "NUMERICAL_EFFECT_CORRESPONDENCE_OPEN"}
    terms = {kind: _term(kind, "CONDITIONAL_SCALAR_ERROR", wire_bounds((-q, q)), evidence=current["identity"])
             for kind, q in radius_terms.items()}
    terms["spatial"] = _term("spatial", "NO_MESH_IN_FROZEN_SCALAR_REDUCED_LAW", ["0/1", "0/1"],
                             evidence=entry["subject"]["law"])
    padding = measurement.get("publication", {}).get("enclosure_padding_si", ["0/1", "0/1"])
    outward_lo, outward_hi = map(read, padding)
    if outward_lo > 0 or outward_hi < 0 or (low + outward_lo, high + outward_hi) != tuple(map(read, published)):
        return {**approach, "reason": "PUBLICATION_EFFECT_CORRESPONDENCE_OPEN"}
    terms["publication"] = _term("publication", "CERTIFIED_OUTWARD_PADDING_ARITHMETIC", padding, evidence=current["identity"])
    terms["threshold"] = _term("threshold", "SOURCE_DECLARED_DECISION_LEVEL", draft["threshold_si"], evidence=draft["identity"])
    return {**approach, "status": "CONDITIONAL_REDUCED_MODEL_ENCLOSURE", "reason": None,
            "source_output": draft["identity"], "datum": current["identity"], "terms": terms,
            "enclosure_si": published, "numerical_enclosure_si": numeric, "centre_si": wire(centre),
            "threshold_margin_si": measurement["margin_si"],
            "numerical_decision": measurement["decision"], "conditional_centre_to_exact_radius_si": wire(radius),
            "coverage": "DETERMINISTIC_UNDER_FROZEN_REDUCED_LAW_METHOD_AND_OPENING",
            "additional_work": "STOP_AT_END_OF_DECLARED_FIXED_INPUT_PATH"}


def _groups(node):
    declarations = {}
    for row in elements(node):
        declaration = fields(row, {"kind", "group"})
        kind, group = (label(declaration[key]) for key in ("kind", "group"))
        need(kind in OPEN_REASONS and kind not in declarations, "UNCERTAINTY_TERMS",
             "choose each nonnumerical uncertainty source at most once", declaration["kind"])
        declarations[kind] = group
    return declarations


def lower(node, experiment, props, rows):
    requested = elements(fields(node, {"targets"})["targets"])
    need(0 < len(requested) <= 32, "UNCERTAINTY_ROSTER", "declare one to thirty-two budget targets", node)
    observations = {_expression_path(item)[0] for item in elements(props["observables"])}
    frozen = {key: experiment[key] for key in ("inputs", "untyped_data", "unresolved_ports")}
    result = {"format": FORMAT, "system": experiment["system"], "method": experiment["method"],
              "frozen_inputs_sha256": digest(frozen), "targets": []}
    covered = set()
    for item in requested:
        spec = fields(item, {"observation", "refinement_axis"}, {"dependence"})
        name = _expression_path(spec["observation"])
        need(name and len(name) == 1 and name[0] in observations and name[0] not in covered, "UNCERTAINTY_TARGET",
             "select each typed observation from this experiment at most once", spec["observation"])
        covered.add(name[0])
        observation = rows[name[0]]
        value = observation["observation"]["measurement"]
        need(value is not None, "UNCERTAINTY_TARGET", "budget terms require the declared observation unit and support",
             spec["observation"])
        axis = label(spec["refinement_axis"])
        need(axis in {*AXES, "joint"}, "UNCERTAINTY_REFINEMENT", "choose a supported refinement axis", spec["refinement_axis"])
        declared = _groups(spec["dependence"]) if "dependence" in spec else {}
        target = {"observation": observation["identity"], "unit": value["unit"], "support": value["support"],
                  "sampling": value.get("sampling"), "axis": axis}
        numerical = _numeric(axis, target, experiment.get("refinement"))
        known = numerical.pop("terms", {}) if numerical is not None else {}
        groups = {kind: declared.get(kind) for kind in OPEN_REASONS}
        terms = []
        for stage, kinds in COLLECTIONS.items():
            for kind in kinds:
                term = known.get(kind) or _term(kind, OPEN_REASONS.get(kind, "OPEN_NUMERICAL_EFFECT"), None)
                terms.append({**term, "layer": stage, "unit": value["unit"], "support": value["support"],
                              "dependence_group": groups.get(kind) if kind in OPEN_REASONS else "same_numerical_trajectory"})
        record = {**target, "terms": terms, "numerical": numerical, "authorized_input_image_si": None,
                  "full_physical_image_si": None, "independent_observation_image_si": None,
                  "coverage": {"forecast": "OPEN_PHYSICAL_AND_INPUT_COVERAGE", "reference": "OPEN_MEASUREMENT_COVERAGE"},
                  "dependence_rule": "KEEP_SHARED_GROUPS_AND_REQUIRE_A_JOINT_IMAGE_OR_WARRANTED_TELESCOPING",
                  "physical_decision": "OPEN", "calibrated_coverage": "OPEN_CALIBRATION"}
        result["targets"].append({**record, "identity": digest(record)})
    return {**result, "identity": digest(result)}
