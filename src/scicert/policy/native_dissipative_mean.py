"""Replay the original fitted mean criterion in the environment adopted by both signers."""
import errno
from pathlib import Path

from scicert.core.budget import Budget, Limits
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.identity import registry_identity
from scicert.core.lean_bridge import LeanInstallation
from scicert.core.owned_kernel import PACKAGE
from scicert.core.owned_library import FORMAT as LIBRARY_FORMAT
from scicert.core.proof_environment import file_hash
from scicert.language.v1 import answer_reference_native as reference, dissipative_criterion_native as driver
from scicert.language.v1 import joint_identification_native, modules, scientific
from scicert.language.v1.ast import LanguageError

from . import dissipative_mean_requirement as mean
from .numerical_requirement import _file


_BINDING = "NATIVE_DISSIPATIVE_MEAN_BINDING"
_PROOF = "NATIVE_DISSIPATIVE_MEAN_PROOF"
_STATES = {"established": "SATISFIED", "witnessed-violation": "VIOLATED", "excluded": "UNRESOLVED"}
_SCOPE = {"empirical_validation_established": False, "physical_qualification_established": False,
          "training_admission_authorized": False, "checkpoint_promotion_authorized": False}


def _incomplete(result, state, reason, **detail):
    return {**result, **_SCOPE, "state": state, "reason": reason,
            "source_criterion_satisfied": result.get("criterion_status") == "established",
            "native_proof_established": False, "selected_requirement_satisfied": False, **detail}


def _theorems(result, receipt, native):
    status = result["criterion_status"]
    finding = receipt["finding"]
    inhabited = status != "excluded"
    require(finding.get("conditioned_fit_status") == ("inhabited" if inhabited else "excluded")
            and finding.get("criterion_status") == status and "diagnostic" not in finding
            and finding.get("criterion_witness_world") == result.get("criterion_witness_world"), _BINDING)
    audits = native.get("input_audits")
    require(type(audits) is dict, _PROOF)
    flags = {**driver.mean.mean_claims(finding, audits), **driver.criterion_claims(finding)}
    stages = flags.pop("original_calibration_chains", None)
    require(receipt.get("original_calibration_chains") == stages and
            all(receipt.get(k) is v for k, v in flags.items()), _PROOF)
    base = driver.mean.NAMESPACE
    scope = driver.NAMESPACE
    tag = driver.fit_tag(finding)
    theorems = [f"{base}.{driver.mean.ORIGINAL_THEOREM}", f"{scope}.{driver.original_theorem(finding)}",
                f"{base}.fit{tag}{'Inhabited' if inhabited else 'Excluded'}"]
    if tag == "Rate":
        theorems.append(f"{base}.originalNetRate")
    elif tag == "Effect":
        theorems.extend((f"{base}.originalIntervention", f"{base}.originalEffect"))
    if status == "established":
        theorems.extend((f"{scope}.{driver.all_fitted_theorem(finding)}", f"{scope}.established"))
    elif status == "witnessed-violation":
        theorems.extend((f"{scope}.selectedWitness", f"{scope}.violation"))
    require(all(name in audits for name in theorems)
            and (f"{base}.fit{tag}Excluded" in audits) == (not inhabited)
            and (f"{scope}.established" in audits) == (status == "established")
            and (f"{scope}.violation" in audits) == (status == "witnessed-violation"), _PROOF)
    return theorems


def _cohort(native, backend, roots, *, recipe=None):
    methods, helpers = native.get("method_sources"), native.get("helper_sources")
    method_pin, helper_pin = reference._source_identity(methods), reference._source_identity(helpers)
    audited = native.get("method_audits")
    method_audit_pin = reference._audit_identity(audited)
    input_audit_pin = reference._audit_identity(native.get("input_audits"))
    if recipe is None:
        modules, methods_to_check, template_helpers = driver.mean.native_dependencies()
        recipe = ([*modules, driver.MODULE], [*methods_to_check, driver.MODULE + ".fits_sound",
                   driver.MODULE + ".separated_sound"], [*template_helpers, Path(driver.__file__), Path(driver.evidence.__file__)])
    required_modules, required_methods, helper_files = map(set, recipe)
    requested_helpers = {"scicert/" + p.resolve().relative_to(PACKAGE).as_posix() for p in helper_files}
    requested_helpers.update("scicert/core/" + name for name in
                             ("owned_kernel.py", "lean_bridge.py", "lean_audit.py", "owned_library.py"))
    require(required_methods <= audited.keys()
            and set(methods) == {name.replace(".", "/") + ".lean" for name in required_modules}
            and requested_helpers <= helpers.keys(), _PROOF)
    library = native.get("owned_library")
    rows = native.get("method_compilations")
    require(type(library) is dict and library.get("format") == LIBRARY_FORMAT and library.get("input_proof_reused") is False
            and type(rows) is list and rows and library.get("modules") == len(rows)
            and library.get("requested_modules") == len(required_modules), _PROOF)
    objects = {}
    for row in rows:
        require(type(row) is dict and row.get("accepted") is True and type(row.get("exit_code")) is int
                and row["exit_code"] == 0 and row.get("compiler") == backend.version and type(row.get("module")) is str
                and row["module"] not in objects and all(reference._pin(row.get(k)) for k in ("source_sha256", "object_sha256")),
                _PROOF)
        module = row["module"]
        if module in required_modules:
            require(row["source_sha256"] == methods[module.replace(".", "/") + ".lean"], _PROOF)
        objects[module] = [row["source_sha256"], row["object_sha256"]]
        roots.update(objects[module])
    require(required_modules <= objects.keys(), _PROOF)
    library_pins = {k: library.get(k) for k in ("manifest_sha256", "binding_sha256", "requested_binding_sha256")}
    require(all(reference._pin(pin) for pin in library_pins.values()) and "host_pin" in library, _PROOF)
    if library["host_pin"] is not None:
        # The external pin identifies the original manifest bytes. The library
        # also supplies a separate identity for its canonical decoded content.
        require(reference._pin(library["host_pin"]), _PROOF)
        library_pins["host_pin"] = library["host_pin"]
    object_pin = raw_digest(canonical(objects))
    roots.update((*methods.values(), *helpers.values(), *library_pins.values(),
                  method_pin, helper_pin, method_audit_pin, input_audit_pin, object_pin))
    return {"method_sources_sha256": method_pin, "helper_sources_sha256": helper_pin, "method_audits_sha256": method_audit_pin,
            "input_audits_sha256": input_audit_pin, "library_objects_sha256": object_pin, "owned_library": library_pins}


def _replay(result, subject, attachments, backend, roots):
    environment, build = subject["proof_environment"], subject["checker_build"]
    require(scientific._unchanged_checker_build() == build, _BINDING)
    source = _file(attachments, subject["source"], modules.MAX_SOURCE_BYTES)
    imports = [_file(attachments, pin, modules.MAX_SOURCE_BYTES) for pin in subject["dependencies"]]
    require(len(source) + sum(map(len, imports)) <= modules.MAX_TOTAL_BYTES, "MODULE_RESOURCE_LIMIT")
    request = _file(attachments, subject["request"])
    q = decode(request)
    originals = scientific._attachments({pin: _file(attachments, pin, scientific.MAX_ATTACHMENT_BYTES)
                                        for pin in subject["originals"]})
    binding = subject["binding"]
    selected = scientific.bind_source(source, dependencies=tuple(imports)).binding(binding)
    profile = mean.CRITERIA_BY_METHOD[result["method"]]
    require(type(q) is dict and q.get("format") == profile.request and selected.category == "inference"
            and selected.profile == mean.PROFILE and selected.language_source_sha256 == subject["source"]
            and selected.value == {k: q.get(k) for k in ("model_digest", "target_id")}, _BINDING)
    if profile == driver.evidence.INTERVENTION:
        require(q.get("intervention") == result.get("requested_intervention") == result["target"]["intervention"], _BINDING)
    budget = Budget(Limits(seconds=backend.timeout, input_integer_bits=256, arithmetic_bits=8192))
    with backend.session(budget), reference._proof_file(backend) as path:
        receipt = joint_identification_native.certify(
            source, request, binding=binding, adopted_digest=subject["request"], attachments=originals,
            installation=backend, proof_path=path, dependencies=imports, budget=budget)
        require(type(receipt) is dict and receipt.get("format") == driver.FORMAT and receipt.get("binding") == binding
                and receipt.get("source_sha256") == subject["source"] and receipt.get("adopted_request_sha256") == subject["request"]
                and "module_lock_sha256" in receipt and receipt["module_lock_sha256"] == selected.module_lock_sha256, _BINDING)
        finding = receipt.get("finding")
        require(type(finding) is dict and finding.get("format") == profile.result
                and finding.get("request_sha256") == subject["request"] and finding.get("originals") == subject["originals"]
                and finding.get("criterion") == q["criterion"] == result.get("requested_criterion")
                and all(finding.get(k) == v for k, v in selected.value.items())
                and raw_digest(canonical(finding, budget.limits)) == result["recomputed_witness"]
                and receipt.get("empirical_qualification_established") is False
                and receipt.get("stationary_sampling_law_established") is False, _BINDING)
        if profile == driver.evidence.INTERVENTION:
            require(finding.get("intervention") == q["intervention"], _BINDING)
        native = receipt.get("native")
        require(type(native) is dict and all(native.get(k) is True for k in ("accepted", "kernel_checked", "per_input_kernel_proof"))
                and native.get("checker_build") == build == scientific._unchanged_checker_build()
                and native.get("registry") == registry_identity() and native.get("proof_environment") == backend.proof_environment.receipt(),
                _PROOF)
        theorems = _theorems(result, receipt, native)
        obj = path.with_suffix(".olean")
        require(path.is_file() and not path.is_symlink() and 0 < path.stat().st_size <= budget.limits.bytes
                and obj.is_file() and not obj.is_symlink() and obj.stat().st_size > 0
                and native.get("proof_source_sha256") == file_hash(path, tick=budget.tick)
                and native.get("proof_object_sha256") == file_hash(obj, tick=budget.tick), _PROOF)
        artifacts = {"format": driver.FORMAT, "binding": binding, "source": subject["source"], "request": subject["request"],
                     "finding": result["recomputed_witness"], "checker_build": build, "proof_environment": environment,
                     "compiler": backend.compiler_digest, "registry": native["registry"], "theorems": theorems,
                     "theorem_source": native["proof_source_sha256"], "theorem_object": native["proof_object_sha256"],
                     "module_lock": selected.module_lock_sha256, **_cohort(native, backend, roots, recipe=driver.native_dependencies(finding))}
        pins = [artifacts[k] for k in ("source", "request", "finding", "checker_build", "proof_environment", "compiler",
                                      "registry", "theorem_source", "theorem_object")]
        for key in ("mean_request_sha256", "mean_finding_sha256", "fit_request_sha256", "fit_finding_sha256"):
            require(finding.get(key) == result.get(key), _BINDING)
            pins.append(finding.get(key))
        if "calibration_chains" in finding:
            artifacts["calibration_chains"] = finding["calibration_chains"]
            for curve, stages in finding["calibration_chains"].items():
                pins.extend((curve, *stages))
        if artifacts["module_lock"] is not None:
            pins.append(artifacts["module_lock"])
        require(all(reference._pin(pin) for pin in pins), _PROOF)
        roots.update(pins)
    return artifacts


def bind_proof(result, subject, attachments, backend, trust):
    """Bind every decisive source verdict, including an empty fit, to its fresh original-input proof."""
    if backend is None:
        return _incomplete(result, "MISSING", "The signed window criterion requires an approved Lean installation")
    try:
        status = result.get("criterion_status")
        require(result.get("method") in mean.NATIVE_METHODS and result.get("subject") == subject
                and status in _STATES and result.get("state") == _STATES[status]
                and result.get("selected_requirement_satisfied") is (status == "established"), _BINDING)
        require(type(backend) is LeanInstallation, "NATIVE_DISSIPATIVE_MEAN_INSTALLATION")
        environment = backend.proof_environment
        require(environment.identity == subject["proof_environment"], "NATIVE_DISSIPATIVE_MEAN_ENVIRONMENT")
        roots = set(result["authority_dependencies"])
        roots.update((subject["source"], subject["request"], subject["checker_build"], environment.identity,
                      backend.compiler_digest, environment.trust_token, registry_identity(),
                      *subject["originals"], *subject["dependencies"], result["recomputed_witness"]))
        blocked = trust.withdrawn | trust.advisories
        # The measured environment is a transitive dependency. Keep its one
        # manifest pin in the gate and identify individual affected files.
        if blocked:
            roots.update(pin for entry in environment.manifest["inventory"].values()
                         if (pin := entry.get("sha256")) in blocked)
        affected = roots & blocked
        if not affected:
            artifacts = _replay(result, subject, attachments, backend, roots)
            roots.add(raw_digest(canonical(artifacts)))
            affected = roots & blocked
        if affected:
            return _incomplete(result, "INADMISSIBLE", "A selected native proof dependency is withdrawn or advised",
                               affected=sorted(affected), authority_dependencies=sorted(roots))
        return {**result, **_SCOPE, "source_criterion_satisfied": status == "established", "native_proof_established": True,
                "native_artifacts": artifacts, "authority_dependencies": sorted(roots)}
    except (VerificationError, LanguageError) as error:
        state = "UNRESOLVED" if reference._status(error.code) == "RESOURCE_LIMIT" else "INADMISSIBLE"
        return _incomplete(result, state, error.code)
    except MemoryError:
        return _incomplete(result, "UNRESOLVED", "RESOURCE_LIMIT")
    except OSError as error:
        limited = isinstance(error, TimeoutError) or error.errno in (errno.ENOMEM, errno.ENOSPC, errno.EMFILE, errno.ENFILE)
        return _incomplete(result, "UNRESOLVED" if limited else "INADMISSIBLE", "NATIVE_DISSIPATIVE_MEAN_PROOF_IO")
