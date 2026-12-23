"""Fresh kernel evidence for a typed reference finding used in answer grading."""
from contextlib import contextmanager
from pathlib import Path
import re
import tempfile

from scicert.core.budget import Budget, Limits
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import OPEN_CODES, RESOURCE_CODES, VerificationError, require
from scicert.core.identity import registry_identity
from scicert.core.lean_audit import ALLOWED
from scicert.core.lean_bridge import LeanInstallation
from scicert.core.proof_environment import file_hash
from scicert.evidence import coupled_history
from . import answer_reference_profiles as profiles, compiler, coupled_history_native, coupled_posterior_native
from .ast import LanguageError
from .scientific import _attachments, _unchanged_checker_build, bind_source


FORMAT = "scicert-native-answer-reference/1"
_PIN = re.compile(r"sha256:[0-9a-f]{64}")
_EXTRA_RESOURCE = {"KERNEL_SOURCE_BYTE_LIMIT", "ARTIFACT_RESOURCE_LIMIT", "MODULE_RESOURCE_LIMIT",
                   "SCIENTIFIC_ATTACHMENT_LIMIT"}
_BINDING = "ANSWER_NATIVE_REFERENCE_BINDING"
_PROOF = "ANSWER_NATIVE_REFERENCE_PROOF"
_DATED_POSTERIOR = "earth_science.stratigraphic_history_posterior"
_DATED_SINGLE = "earth_science.stratigraphic_identification"
_DATED_ROSTER = "earth_science.stratigraphic_history_set"
_DATED_KEYS = (("chronology_digest", "chronology"), ("target_event", "target_event"), ("target_id", "target_id"))
_FIELD_ARGUMENTS = {
    _DATED_POSTERIOR: (*_DATED_KEYS, ("models_digest", "models")),
    _DATED_ROSTER: (*_DATED_KEYS, ("models_digest", "models")),
    _DATED_SINGLE: (*_DATED_KEYS, ("model_digest", "model"), ("archive_history", "archive_history")),
}


def _pin(value):
    return type(value) is str and _PIN.fullmatch(value) is not None


def _status(code):
    if code in RESOURCE_CODES or code in _EXTRA_RESOURCE:
        return "RESOURCE_LIMIT"
    return "UNRESOLVED" if code in OPEN_CODES else None


def _record(base, status, **fields):
    record = {**base, "status": status, **fields}
    return {**record, "identity": compiler.digest(record)}


@contextmanager
def _proof_file(installation):
    if installation.artifact_directory is None:
        with tempfile.TemporaryDirectory(prefix="scicert-answer-reference-") as directory:
            yield Path(directory) / "AnswerReference.lean"
    else:
        destination = Path(installation.artifact_directory)
        destination.mkdir(parents=True, exist_ok=True)
        yield Path(tempfile.mkdtemp(prefix="answer-reference-", dir=destination)) / "AnswerReference.lean"


def _audit_identity(audits):
    require(type(audits) is dict and audits, _PROOF)
    for name, audit in audits.items():
        require(type(name) is str and name and type(audit) is dict
                and audit.get("printed") is True and audit.get("passed") is True
                and type(audit.get("axioms")) is list and all(type(a) is str and a in ALLOWED for a in audit["axioms"]),
                _PROOF)
    return compiler.digest(audits)


def _source_identity(sources):
    require(type(sources) is dict and sources and all(type(name) is str and name and _pin(pin)
                                                      for name, pin in sources.items()), _PROOF)
    return compiler.digest(sources)


def _mixture_lineage(base, receipt):
    finding = receipt["finding"]
    require(receipt.get("base_request_sha256") == base["base_request_sha256"] == finding.get("base_request_sha256")
            and _pin(receipt.get("base_finding_sha256"))
            and receipt["base_finding_sha256"] == finding.get("base_finding_sha256")
            and receipt.get("family_status") == finding.get("family_status")
            and type(finding.get("family_generators")) is dict, _BINDING)
    positive = sorted(name for name, row in finding["family_generators"].items() if row["status"] == "BOUNDED")
    require(receipt.get("family_positive_support_kernel_checked") is bool(positive), _PROOF)
    record = {**base, "base_finding_sha256": receipt["base_finding_sha256"],
              "family_status": finding["family_status"], "positive_generators": positive}
    if base["native_format"] == profiles.MIXTURE_RANGE_RECEIPT:
        require(receipt.get("family_request_sha256") == base["family_request_sha256"] == finding.get("family_request_sha256")
                and _pin(receipt.get("family_finding_sha256"))
                and receipt["family_finding_sha256"] == finding.get("family_finding_sha256")
                and all(key in receipt and receipt[key] == finding.get(key)
                        for key in ("probability_range_status", "probability_range_witnesses"))
                and finding.get("probability_range_query") == base["probability_range_query"]
                and type(finding.get("probability_range")) is dict
                and type(finding["probability_range"].get("exact")) is bool
                and receipt.get("exact_probability_range_kernel_checked") is finding["probability_range"]["exact"], _BINDING)
        record.update(family_finding_sha256=receipt["family_finding_sha256"],
                      probability_range_status=receipt["probability_range_status"],
                      probability_range_witnesses=receipt["probability_range_witnesses"])
    return record


def _checked(base, receipt, theorem, proof_digest, installation, *, audits=None):
    require(type(receipt) is dict and receipt.get("format") == base["native_format"]
            and receipt.get("binding") == base["binding"] and receipt.get("source_sha256") == base["source_sha256"]
            and receipt.get("adopted_request_sha256") == base["request_sha256"]
            and "module_lock_sha256" in receipt and receipt["module_lock_sha256"] == base["module_lock_sha256"]
            and type(receipt.get("finding")) is dict and compiler.digest(receipt["finding"]) == base["finding_sha256"],
            _BINDING)
    if base["native_format"] in (profiles.DATED_SET_RECEIPT, profiles.DATED_RECEIPT):
        from . import coupled_stratigraphic_native

        dynamics = coupled_stratigraphic_native.dynamics_receipt(
            receipt["finding"], posterior=base["native_format"] == profiles.DATED_RECEIPT)
    elif base["native_format"] in (profiles.REFINED_RECEIPT, profiles.HORIZON_MEAN_RECEIPT, profiles.SUBWINDOW_MEAN_RECEIPT,
                                   profiles.PASSAGE_RECEIPT, profiles.GUARDED_RECEIPT, *profiles.OBSERVED_RECEIPTS):
        driver, _ = profiles.fitted_driver(base["native_format"])
        native = receipt.get("native")
        require(type(native) is dict and type(native.get("input_audits")) is dict, _PROOF)
        dynamics = driver.dynamics_receipt(receipt["finding"], native["input_audits"])
        if base["native_format"] in profiles.OBSERVED_RECEIPTS:
            registered_chains = driver.chain_claims(receipt["finding"], native["input_audits"])
            require(all(receipt.get(k) == v for k, v in registered_chains.items()), _PROOF)
        if base["native_format"] in (profiles.GUARDED_RECEIPT, *profiles.OBSERVED_RECEIPTS):
            age_claims = driver.checked_prior_age_receipt(receipt, receipt["finding"], native["input_audits"])
            if age_claims:
                flag = "original_prior_constrained_reading_ages_kernel_checked"
                base = {**base, "prior_constrained_reading_ages": age_claims["original_prior_constrained_reading_ages"],
                        "required_claims": sorted(set(base["required_claims"]) | {flag})}
    elif base["native_format"] in (profiles.SENSITIVITY_RECEIPT, profiles.MIXTURE_RECEIPT, profiles.MIXTURE_FAMILY_RECEIPT,
                                   profiles.MIXTURE_RANGE_RECEIPT, profiles.MIXTURE_CHRONOLOGY_RECEIPT,
                                   profiles.MIXTURE_CHRONOLOGY_JOINT_RECEIPT,
                                   profiles.MIXTURE_CONFLICT_RECEIPT, profiles.MIXTURE_REFINED_RECEIPT,
                                   profiles.DISSIPATIVE_MEAN_RECEIPT, profiles.DISSIPATIVE_CRITERION_RECEIPT):
        # These drivers certify the underlying ODE studies as part of their aggregate proof.
        dynamics = {}
    else:
        dynamics = coupled_history_native.dynamics_receipt(receipt["finding"]["ode_traces"])
    chains = receipt["finding"].get("calibration_chains")
    if chains is not None:
        require(type(chains) is dict and chains and receipt.get("original_calibration_chains") == chains
                and receipt.get("original_calibration_chains_kernel_checked") is True, "ANSWER_NATIVE_REFERENCE_CLAIM")
        base = {**base, "calibration_chains": chains, "required_claims": sorted(
            set(base["required_claims"]) | {"original_calibration_chains_kernel_checked"})}
        for field in ("calibration_chains_by_wrapper", "calibration_chains_by_calibration"):
            if field in receipt["finding"]:
                inventory = receipt["finding"][field]
                require(type(inventory) is dict and receipt.get("original_" + field) == inventory,
                        "ANSWER_NATIVE_REFERENCE_CLAIM")
                base[field] = inventory
    if base["native_format"] in (profiles.MIXTURE_FAMILY_RECEIPT, profiles.MIXTURE_RANGE_RECEIPT):
        base = _mixture_lineage(base, receipt)
    if dynamics:
        require(all(receipt.get(k) == v for k, v in dynamics.items()), "ANSWER_NATIVE_REFERENCE_CLAIM")
        base = {**base, "source_dynamics": dynamics, "required_claims": sorted(
            set(base["required_claims"]).union(k for k in dynamics if k.endswith("_kernel_checked")))}
    require(all(receipt.get(claim) is True for claim in base["required_claims"]), "ANSWER_NATIVE_REFERENCE_CLAIM")
    native = receipt.get("native")
    require(type(native) is dict and all(native.get(k) is True for k in
                                         ("accepted", "kernel_checked", "per_input_kernel_proof"))
            and native.get("checker_build") == base["checker_build"] == _unchanged_checker_build()
            and native.get("registry") == registry_identity()
            and type(native.get("proof_environment")) is dict
            and native["proof_environment"].get("manifest_sha256") == base["proof_environment_sha256"]
            and native.get("proof_source_sha256") == proof_digest and type(native.get("input_audits")) is dict
            and (audits is None or set(native["input_audits"]) == set(audits))
            and theorem in native["input_audits"] and _pin(installation.compiler_digest), _PROOF)
    return _record(base, "CHECKED", original_input_theorem=theorem,
                   proof_source_sha256=native["proof_source_sha256"], compiler_sha256=installation.compiler_digest,
                   registry=native["registry"], method_sources_sha256=_source_identity(native.get("method_sources")),
                   helper_sources_sha256=_source_identity(native.get("helper_sources")),
                   method_audits_sha256=_audit_identity(native.get("method_audits")),
                   input_audits_sha256=_audit_identity(native["input_audits"]))


def _require_originals(originals, finding, *required):
    pins = finding.get("originals")
    require(type(originals) is dict
            and type(pins) is list and all(_pin(pin) for pin in pins)
            and pins == sorted(set(pins)) and all(_pin(pin) and pin in pins for pin in required)
            and set(pins) <= originals.keys(), _BINDING)


def _sensitivity_theorems(namespace, finding, audits):
    status = finding.get("sensitivity_status")
    require(status in ("demonstrated-difference", "identical-attainable-sets", "inconclusive")
            and finding.get("comparison_credit_eligible") is (status != "inconclusive"), _BINDING)
    names = [f"{namespace}.originalSensitivityConclusion"]
    if status == "demonstrated-difference":
        names.append(f"{namespace}.originalDistinguishingTarget")
    require(all(name in audits for name in names), _PROOF)
    return names


def _field_posterior_evidence(base, source, dependencies, request, originals, finding, installation, budget):
    from . import stratigraphic_posterior_native as field

    require(base["native_format"] == field.COUPLED_FORMAT, _BINDING)
    with _proof_file(installation) as path:
        receipt = field.certify(source, request, binding=base["binding"], adopted_digest=base["request_sha256"],
                                attachments=originals, installation=installation, proof_path=path,
                                dependencies=dependencies, budget=budget)
        require(path.is_file() and not path.is_symlink() and path.stat().st_size <= budget.limits.bytes, _PROOF)
        theorem = f"{field.NAMESPACE}.original_posterior_arithmetic"
        # The field certifier checks the full audit roster from its own single rendering.
        return _checked(base, receipt, theorem, file_hash(path, tick=budget.tick), installation)


def certify_reference(source, dependencies, *, binding, request, request_digest, attachments, finding, module_lock,
                      environment, checker_build, installation, required_claims, expected_format):
    """Reconstruct the full scientific finding and check its original-byte theorem in the approved installation."""
    require(type(installation) is LeanInstallation, "ANSWER_NATIVE_INSTALLATION")
    require(_pin(environment) and installation.proof_environment.identity == environment, "ANSWER_NATIVE_ENVIRONMENT")
    require(_pin(checker_build) and checker_build == _unchanged_checker_build(), "ANSWER_REFERENCE_BUILD")
    require(type(source) is bytes and type(dependencies) in (tuple, list)
            and all(type(item) is bytes for item in dependencies) and type(request) is bytes
            and raw_digest(request) == request_digest and type(binding) is str and binding
            and (module_lock is None or _pin(module_lock)) and type(finding) is dict, _BINDING)
    require(type(required_claims) in (tuple, list, set, frozenset) and required_claims
            and all(type(k) is str and k for k in required_claims), "ANSWER_NATIVE_REFERENCE_CLAIM")
    selected = bind_source(source, dependencies=tuple(dependencies)).binding(binding)
    require(selected.category == "inference" and selected.module_lock_sha256 == module_lock
            and selected.language_source_sha256 == raw_digest(source), _BINDING)
    request_value = decode(request)
    require(type(request_value) is dict and type(request_value.get("format")) is str, _BINDING)
    request_format = request_value["format"]
    result_format = profiles.result_format(selected.profile, request_format)
    is_field = selected.profile in _FIELD_ARGUMENTS
    sensitivity = selected.profile == profiles.SENSITIVITY
    mixture = selected.profile == profiles.MIXTURE
    window_mean = selected.profile == profiles.DISSIPATIVE_MEAN
    bounded = selected.profile in (profiles.REFINED_SET, profiles.REFINED_POSTERIOR, profiles.HORIZON_MEAN, profiles.THRESHOLD_PASSAGE,
                                   profiles.GUARDED_RESPONSE, *profiles.OBSERVED_OPERATORS)
    dated_set = selected.profile in (_DATED_SINGLE, _DATED_ROSTER)
    request_key = "request" if dated_set else "request_sha256"
    pin_key = "protocol_digest" if sensitivity or mixture else "model_digest"
    keys = _FIELD_ARGUMENTS.get(selected.profile, ((pin_key, pin_key), ("target_id", "target_id")))
    if selected.profile in profiles.OBSERVED_OPERATORS:
        keys += (("observations_digest", "observations_digest"),)
    arguments = selected.value
    binding_request = (request_value.get("study") if expected_format == profiles.MIXTURE_CONFLICT_RECEIPT else request_value)
    require(profiles.receipt_format(selected.profile, request_format) == expected_format
            and type(binding_request) is dict
            and finding.get(request_key) == request_digest
            and finding.get("format") == result_format and all(
                arguments[source_key] == binding_request.get(key) == finding.get(key) for source_key, key in keys),
            _BINDING)
    base = {"format": FORMAT, "binding": binding, "source_sha256": raw_digest(source),
            "dependency_sha256": sorted(raw_digest(d) for d in dependencies), "request_sha256": request_digest,
            "finding_sha256": compiler.digest(finding), "module_lock_sha256": module_lock,
            "proof_environment_sha256": environment, "checker_build": checker_build, "native_format": expected_format,
            "required_claims": sorted(set(required_claims))}
    if "diagnostic" in finding:
        diagnostic = finding["diagnostic"]
        require(finding.get("result_kind") == "unresolved" and type(diagnostic) is dict
                and type(diagnostic.get("code")) is str, _BINDING)
        status = _status(diagnostic["code"])
        require(status is not None and finding.get("status") == ("OPEN" if status == "UNRESOLVED" else status), _BINDING)
        return _record(base, status, code=diagnostic["code"])
    require(finding.get("status") == "OPEN", _BINDING)

    limits = (Limits(seconds=installation.timeout, input_integer_bits=256, arithmetic_bits=8192)
              if is_field or sensitivity or mixture or window_mean or bounded else Limits(seconds=installation.timeout))
    budget = Budget(limits)
    try:
        originals = _attachments(attachments)
        with installation.session(budget):
            if is_field:
                _require_originals(originals, finding, finding["chronology"],
                                   finding["model" if selected.profile == _DATED_SINGLE else "models"])
            if selected.profile == _DATED_POSTERIOR:
                return _field_posterior_evidence(base, source, dependencies, request, originals,
                                                 finding, installation, budget)
            if dated_set:
                from . import coupled_stratigraphic_native as driver

                code, audits, fresh, lock = driver.render_study(request, originals, selected, budget)
                theorem = f"{driver.NAMESPACE}.{driver.BOUNDS_THEOREM}"
            elif bounded:
                driver, name = profiles.fitted_driver(expected_format)
                pins = [arguments["model_digest"], finding.get("physical_model")]
                if selected.profile in profiles.OBSERVED_OPERATORS:
                    pins.append(arguments["observations_digest"])
                _require_originals(originals, finding, *pins)
                code, audits, fresh, lock = driver.render_study(selected, request, request_digest, originals, budget)
                theorem = f"{driver.NAMESPACE}.{name}"
            elif window_mean:
                from .joint_identification_native import window_mean_driver

                driver = window_mean_driver(request_format)
                _require_originals(originals, finding, arguments["model_digest"], finding.get("physical_model"))
                code, audits, fresh, lock = driver.render_study(selected, request, request_digest, originals, budget)
                theorem = f"{driver.NAMESPACE}.{driver.ORIGINAL_THEOREM}"
                if expected_format == profiles.DISSIPATIVE_CRITERION_RECEIPT:
                    theorem = f"{driver.NAMESPACE}.{driver.original_theorem(fresh)}"
                    verified = {key for key, holds in driver.criterion_claims(fresh).items() if holds}
                    base["required_claims"] = sorted(set(base["required_claims"]) | verified)
            elif mixture:
                from .joint_identification_native import calibration_mixture_driver

                driver = calibration_mixture_driver(request_format)
                if expected_format in (profiles.MIXTURE_FAMILY_RECEIPT, profiles.MIXTURE_RANGE_RECEIPT):
                    from scicert.evidence.calibration_mixture_family import base_request

                    family_value = request_value
                    if expected_format == profiles.MIXTURE_RANGE_RECEIPT:
                        from scicert.evidence.calibration_mixture_attainment import family_request, read_query

                        derived = family_request(request_value, budget)
                        base["family_request_sha256"] = raw_digest(derived)
                        base["probability_range_query"] = read_query(request_value)
                        family_value = decode(derived, budget.limits)
                    base["base_request_sha256"] = raw_digest(base_request(family_value, budget))

                _require_originals(originals, finding, arguments["protocol_digest"], finding.get("physical_model"))
                code, audits, fresh, lock = driver.render_study(selected, request, request_digest, originals, budget)
                theorem = f"{driver.NAMESPACE}.{driver.ORIGINAL_THEOREM}"
            elif sensitivity:
                from . import calibrated_sensitivity_native as driver

                _require_originals(originals, finding, arguments["protocol_digest"], finding.get("physical_model"))
                code, audits, fresh, lock = driver.render_study(selected, request, request_digest, originals, budget)
                theorem = f"{driver.NAMESPACE}.originalSensitivity"
                base = {**base, "required_conclusion_theorems": _sensitivity_theorems(driver.NAMESPACE, fresh, audits)}
            else:
                is_set = selected.profile == "measurement_inference.coupled_history_set"
                driver = coupled_history_native if is_set else coupled_posterior_native
                suffix = "originalCoupledHistory" if is_set else (
                    "originalChronologyPosterior" if result_format in coupled_history.CHRONOLOGY_FORMATS.values()
                    else "originalCoupledPosterior")
                theorem = f"{coupled_history_native.NAMESPACE}.{suffix}"
                code, audits, fresh, lock = driver.render_study(selected, request, request_digest, originals, budget)
            require(lock == module_lock and type(fresh) is dict and compiler.digest(fresh) == base["finding_sha256"]
                    and "diagnostic" not in fresh and theorem in audits, _BINDING)
            with _proof_file(installation) as path:
                receipt = driver.certify_rendered(source, binding=binding, adopted_digest=request_digest,
                                                  installation=installation, proof_path=path, budget=budget,
                                                  code=code, audits=audits, finding=fresh, lock=lock)
            evidence = _checked(base, receipt, theorem, raw_digest(code.encode("utf-8")), installation, audits=audits)
        return evidence
    except (VerificationError, LanguageError) as error:
        status = _status(error.code)
        if status is None:
            raise
        return _record(base, status, code=error.code)
