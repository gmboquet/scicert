"""Protected originals and certificate material for a registered posterior-range decision."""
from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..evidence import calibrated_originals, calibrated_proxy_history, calibration_mixture_posterior as mixture
from ..evidence import calibration_chronology_refinement as refinement
from ..evidence import finite_world_measurements as models
from ..packages.evidence import original_bytes
from ..policy import calibration_family_requirement, identification_reward as reward, probability_range_decisions


def wrappers(protocol, document):
    code = "DECISION_ORIGINAL_ROLES"
    require(type(protocol) is dict and protocol.keys() == {"format", "target_id", "physical_model", "calibrations"}
            and protocol["format"] == mixture.PROTOCOL, code)
    reward._digest(protocol["physical_model"])
    registered = protocol["calibrations"]
    models._inventory(registered, 2)
    result = {}
    for name, pin in sorted(registered.items()):
        reward._digest(pin)
        wrapper = document(pin)
        require(type(wrapper) is dict and wrapper.keys() == {"format", "physical_model", "calibrations"}
                and wrapper["format"] == calibrated_proxy_history.MODEL
                and wrapper["physical_model"] == protocol["physical_model"], code)
        curves = wrapper["calibrations"]
        models._inventory(curves, 1)
        for curve in curves.values():
            reward._digest(curve)
        result[name] = curves
    require(len(set(registered.values())) == len(registered), code)
    return result


def derived_dependencies(finding):
    pins = calibration_family_requirement.dependencies(finding)
    fields = ("request_sha256",)
    if finding["format"] == mixture.RANGE_RESULT:
        fields += ("family_request_sha256", "family_finding_sha256")
    elif finding["format"] == refinement.RESULT:
        code = "FORWARD_CASE_PROOF_BINDING"
        meshes = finding.get("mesh_inputs")
        require(type(meshes) is dict and meshes.keys() == set(refinement.PHASES), code)
        for mesh in meshes.values():
            require(type(mesh) is dict and type(mesh.get("child_findings")) is dict
                    and mesh["child_findings"].keys() == finding["calibrations"].keys(), code)
            for member in (mesh, *mesh["child_findings"].values()):
                require(type(member) is dict, code)
                for key in ("request_sha256", "finding_sha256"):
                    pin = member.get(key)
                    reward._digest(pin)
                    pins.add(pin)
    else:
        require(finding["format"] == mixture.CHRONOLOGY_RESULT, "FORWARD_CASE_PROOF_BINDING")
    for field in fields:
        pin = finding[field]
        reward._digest(pin)
        pins.add(pin)
    return pins


def proof_material(row, task, found, request, files):
    code = "FORWARD_CASE_PROOF_BINDING"

    def document(pin):
        return decode(original_bytes(files, pin, error_code=code), reward.LIMITS)

    protocol = document(row["reference"])
    groups = wrappers(protocol, document)
    model_pin = protocol["physical_model"]
    model = document(model_pin)
    full = found["posterior_finding"]
    expected = probability_range_decisions.REQUEST_RESULTS.get(task["posterior_request"]["format"])
    require(expected is not None and type(full) is dict and full.get("format") == expected
            and full.get("protocol_digest") == row["reference"] and full.get("request_sha256") == raw_digest(request)
            and full.get("target_id") == protocol["target_id"] == task["target_id"]
            and found.get("probability") == task["probability"]
            and found.get("probability_range_query") == task["posterior_request"]["probability_range_query"]
            and found["probability_range_query"] == full.get("probability_range_query")
            and full.get("physical_model") == model_pin and full.get("calibrations") == protocol["calibrations"]
            and type(model) is dict and model.get("format") == models.CONTINUOUS_FORMAT
            and model.get("target_id") == task["target_id"], code)
    observations = sorted({channel["source"] for channel in model["channels"].values()})
    worlds = {name: world["dynamics"] for name, world in model["worlds"].items()}
    simulations = sorted(set(worlds.values()))
    curves = sorted({pin for group in groups.values() for pin in group.values()})
    wrapper_pins = sorted(protocol["calibrations"].values())
    private = {row["reference"], model_pin, *observations, *curves, *wrapper_pins}
    require(full.get("worlds") == worlds and observations == found["measurement_digests"]
            and simulations == found["simulation_digests"] and private.isdisjoint(simulations)
            and full.get("originals") == sorted(private | set(simulations))
            and set(row["protected_json"]) == private | ({row["input"]} if "input" in row else set())
            and all(group.keys() == model["channels"].keys() for group in groups.values()), code)
    result = {"physical_model": model_pin, "calibrations": curves, "wrappers": wrapper_pins,
              "posterior_finding_sha256": raw_digest(canonical(full)), "probability": task["probability"],
              "probability_range_query": full["probability_range_query"],
              "probability_range_witnesses": full["probability_range_witnesses"],
              "posterior_dependencies": sorted(derived_dependencies(full))}
    chains = calibrated_originals.calibration_chains(curves, document, Budget())
    require(full.get("calibration_chains", {}) == chains, code)
    if chains:
        result["calibration_chains"] = chains
    return result
