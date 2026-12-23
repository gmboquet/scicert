"""Run the approved GeoLean scientific-chain command on the same original bytes."""

from contextlib import contextmanager
from dataclasses import dataclass
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic

from ..core import proof_environment
from ..core.codec import _float, _integer, _pairs, canonical, decode, raw_digest
from ..core.errors import RESOURCE_CODES, VerificationError, require
from ..core.identity import build_identity, registry_identity
from ..core.lean_audit import audit_declaration, axiom_reports
from ..core.lean_bridge import _compiler_process
from ..core.store import ContentStore
from .bounded_original import _read_file
from .geolean_handoff_common import (
    LIMITS, MAX_AXIOM_LOG_BYTES, MAX_ORIGINAL_BYTES, MAX_TOTAL_BYTES, fields, named_axiom_audits, original_reader,
)
from .host_originals import HostOriginals
from .published_originals import _directory_entries, _open_original, _require_same_entries
from .soundness_review import REVIEW_MODULE as _STATEMENT_REVIEW_MODULE, _BINDING as _STATEMENT_BINDING
from .workload_measurement import _digest


FORMAT = "scicert-scientific-chain-geolean-local-replay/1"
THEOREM = "ScientificChainInput.originalsAndReplaySoundness"
ROLE_THEOREMS = {
    "coupled-physics": "ScientificChainInput.coupledPhysicsFromOriginals",
    "dated-chronology": "ScientificChainInput.datedChronologyFromOriginals",
    "fossil-observations": "ScientificChainInput.fossilObservationsFromOriginals",
    "historical-identification": "ScientificChainInput.historicalIdentificationFromOriginals",
}
_NATIVE_RESULT = "geolean-original-scientific-chain-replay/1"
_NATIVE_SCOPE = "original-document-grammar-and-conditional-report-soundness"
_REPORT_PREFIX = "GEOLEAN_SCIENTIFIC_CHAIN_REPORT="
_CODE = "SCIENTIFIC_CHAIN_GEOLEAN_LOCAL"
_ROLES = ("source", "request", "physics")
_FILES = {
    "receipt.json": ("receipt_sha256", 16 * 1024 * 1024),
    "Proof.lean": ("proof_source_sha256", MAX_ORIGINAL_BYTES),
    "Proof.olean": ("proof_object_sha256", MAX_ORIGINAL_BYTES),
    "compiler-executions.json": ("compiler_executions_sha256", MAX_AXIOM_LOG_BYTES),
}
EMPIRICAL_REPLAY_INPUTS = "scicert-scientific-chain-empirical-local-inputs/1"
EMPIRICAL_REPLAY_CAPTURE = "scicert-scientific-chain-empirical-local-capture/1"
EMPIRICAL_REPLAY_RECEIPT = "scicert-scientific-chain-empirical-local-receipt/1"
EMPIRICAL_PROPOSITION_APPROVAL = "scicert-scientific-chain-empirical-proposition-approval/1"
_EMPIRICAL_PROPOSITION_MODULE = "GeoLean.Proof.ScientificChainEmpiricalPropositions"
_EMPIRICAL_PROPOSITION_PATH = _EMPIRICAL_PROPOSITION_MODULE.replace(".", "/")
_EMPIRICAL_OUTPUTS = {**_FILES, "axioms.log": ("axiom_log_sha256", MAX_AXIOM_LOG_BYTES)}
_EMPIRICAL_SOURCE_ROLES = (*_ROLES, "packet", "replay_selection")
_EMPIRICAL_BINDING = ("request_sha256", "return_sha256", "selected_inputs_sha256", "executable_sha256",
                      "checker_sha256", "registry_sha256", "proof_environment_sha256")


def _empirical_selected_inputs(request_raw, request, companion):
    closure = request["source_closure"]
    return canonical({
        "format": EMPIRICAL_REPLAY_INPUTS, "request_sha256": raw_digest(request_raw),
        "return_sha256": companion["return_sha256"], "proof_environment_sha256": closure["proof_environment_sha256"],
        "claims": companion["claims"], "premise_discharges": companion["premise_discharges"],
        "observations": closure["observations"],
        "original_roles": {role: closure["original_roles"][role] for role in _EMPIRICAL_SOURCE_ROLES},
    }, LIMITS)


def _empirical_theorem_types(request_raw, request, companion, code):
    from .scientific_chain_handoff import EMPIRICAL_PROOF_THEOREM

    # The expected Lean terms use the separately approved constructors. The
    # proof producer supplies neither an expression nor an elaborator here.
    discharges, premises = companion["premise_discharges"], request["required_premise_discharges"]
    require(type(premises) is list and type(discharges) is list and len(premises) == len(discharges) > 0,
            code + "_PREMISES")
    request_term = json.dumps(request_raw.decode("ascii"))
    arguments = []
    wrappers = {"target": (EMPIRICAL_PROOF_THEOREM, "SciCertEmpiricalTargetType")}
    expressions = {}
    for index, (premise, discharge) in enumerate(zip(premises, discharges, strict=True)):
        require(type(premise["ordinal"]) is type(discharge["ordinal"]) is int
                and premise["ordinal"] == discharge["ordinal"] == index
                and _digest(premise["premise_sha256"]) and _digest(discharge["original_sha256"])
                and premise["premise_sha256"] == discharge["premise_sha256"], code + "_PREMISES")
        role = f"premise-{index}"
        premise_root, original_root = map(json.dumps, (premise["premise_sha256"], discharge["original_sha256"]))
        arguments.append(f"({index}, {premise_root}, {original_root})")
        wrappers[role] = (f"ScientificChainEmpirical.dischargePremise{index}", f"SciCertEmpiricalPremiseType{index}")
        expressions[role] = f"{_EMPIRICAL_PROPOSITION_MODULE}.premise {request_term} {index} {premise_root} {original_root}"
    expressions["target"] = f"{_EMPIRICAL_PROPOSITION_MODULE}.target {request_term} [{', '.join(arguments)}]"
    claims = fields(companion["claims"], wrappers, code + "_CLAIMS")
    require(all(claims[role].get("declaration") == theorem for role, (theorem, _) in wrappers.items()), code + "_CLAIMS")
    lines = ["import Lean", f"import {_EMPIRICAL_PROPOSITION_MODULE}", "import Proof",
             _STATEMENT_BINDING.replace(_STATEMENT_REVIEW_MODULE, "Proof")]
    for role, (theorem, wrapper) in wrappers.items():
        lines.extend((f"#scicert_bind_statement {json.dumps(expressions[role])} to {theorem} as {wrapper}",
                      f"#print axioms {theorem}", f"#print axioms {wrapper}"))
    source = ("\n".join(lines) + "\n").encode("utf-8")
    require(len(source) <= MAX_ORIGINAL_BYTES, code + "_LIMIT")
    return source, wrappers


def empirical_proposition_approval(raw, expected_sha256, *, environment, blocked):
    code = _CODE + "_EMPIRICAL_TYPES_APPROVAL"
    require(type(raw) is bytes and 0 < len(raw) <= LIMITS.bytes and raw_digest(raw) == expected_sha256
            and expected_sha256 not in blocked, code)
    approved = fields(decode(raw, LIMITS), (
        "format", "proof_environment_sha256", "module_source_sha256", "module_object_sha256",
    ), code)
    require(approved["format"] == EMPIRICAL_PROPOSITION_APPROVAL and _digest(environment)
            and approved["proof_environment_sha256"] == environment and environment not in blocked
            and all(_digest(approved[key]) and approved[key] not in blocked
                    for key in ("module_source_sha256", "module_object_sha256"))
            and approved["module_source_sha256"] != approved["module_object_sha256"], code)
    return approved


@dataclass(frozen=True)
class EmpiricalScientificChainGeoLeanInstallation:
    """An independently selected verifier for full-scope empirical proofs."""

    executable: Path
    executable_sha256: str
    checker_sha256: str
    registry_sha256: str
    bundle: Path
    seconds: int = 240

    @contextmanager
    def stage(self, request_raw, companion, prepared, *, discharge_original, blocked):
        """Stage exactly the selected inputs in a verifier-owned temporary directory."""
        from .scientific_chain_handoff import EMPIRICAL_PROOF_REQUEST, EMPIRICAL_PROOF_THEOREM

        code = _CODE + "_EMPIRICAL_STAGE"
        require(type(request_raw) is bytes and 0 < len(request_raw) <= LIMITS.bytes, code + "_REQUEST")
        request_pin = raw_digest(request_raw)
        request = decode(request_raw, LIMITS)
        require(type(request) is dict and request.get("format") == EMPIRICAL_PROOF_REQUEST
                and request_raw == canonical(request, LIMITS) and companion["request_sha256"] == request_pin
                and companion["status"] == "AUTHENTICATED_EMPIRICAL_PROOF_RETURN"
                and companion["local_kernel_replay_established"] is False
                and companion["claims"]["target"]["declaration"] == EMPIRICAL_PROOF_THEOREM, code + "_REQUEST")
        closure, manifest = request["source_closure"], prepared["manifest"]
        require(prepared["publication_sha256"] == closure["publication_sha256"]
                and manifest["roles"] == closure["original_roles"] and manifest["observations"] == closure["observations"],
                code + "_PUBLICATION")
        require(prepared["candidate"] == {"checker_build": build_identity(), "registry_digest": registry_identity()},
                code + "_CANDIDATE")
        roles = closure["original_roles"]
        inputs = fields(prepared["inputs"], _ROLES, code + "_INPUTS")
        payloads = {**inputs, "packet": prepared["packet"], "replay_selection": prepared["replay_selection"]}
        require(all(type(raw) is bytes and 0 < len(raw) <= MAX_ORIGINAL_BYTES and raw_digest(raw) == roles.get(role)
                    for role, raw in payloads.items()), code + "_INPUTS")
        sizes = {row["sha256"]: row["bytes"] for row in closure["observations"]}
        attachments = prepared["attachments"]
        require(type(attachments) is dict and attachments.keys() == sizes.keys()
                and all(type(raw) is bytes and 0 < len(raw) == sizes[pin] <= MAX_ORIGINAL_BYTES and raw_digest(raw) == pin
                        for pin, raw in attachments.items()), code + "_OBSERVATIONS")

        discharged = companion["premise_discharges"]
        require([(row["ordinal"], row["premise_sha256"]) for row in discharged]
                == [(row["ordinal"], row["premise_sha256"]) for row in request["required_premise_discharges"]],
                code + "_PREMISES")
        discharge_pins = [row["original_sha256"] for row in discharged]
        archived = companion["proof_artifacts"]
        prior = closure["proof_originals"]
        excluded = {closure["proof_report_sha256"], prior["proof_source_sha256"], prior["proof_object_sha256"],
                    archived["proof_source_sha256"], archived["proof_object_sha256"], archived["axiom_log_sha256"]}
        source_pins = {roles[role] for role in payloads} | attachments.keys()
        require(source_pins.isdisjoint(excluded | blocked) and len(set(discharge_pins)) == len(discharge_pins)
                and set(discharge_pins).isdisjoint(excluded | source_pins | blocked), code + "_RETAINED_PROOF")

        require(type(self.seconds) is int and 0 < self.seconds <= 3600, code + "_TIMEOUT")
        deadline = monotonic() + self.seconds

        def remaining():
            seconds = deadline - monotonic()
            require(seconds > 0, "TIME_LIMIT")
            return seconds

        runner_pins = (self.executable_sha256, self.checker_sha256, self.registry_sha256)
        require(all(map(_digest, runner_pins)) and len(set(runner_pins)) == 3
                and set(runner_pins).isdisjoint(excluded | blocked | source_pins | set(discharge_pins)), code + "_RUNNER")
        runner, bundle = self.executable.resolve(strict=True), self.bundle.resolve(strict=True)
        require(runner.is_file() and os.access(runner, os.X_OK)
                and raw_digest(_read_file(runner, MAX_ORIGINAL_BYTES, code + "_RUNNER")) == self.executable_sha256,
                code + "_RUNNER")
        environment = companion["proof_environment_sha256"]
        require(environment == closure["proof_environment_sha256"] and environment not in blocked, code + "_ENVIRONMENT")
        metadata = proof_environment.load_manifest(bundle / "manifest.json", environment)
        inventory, compiler = metadata["inventory"], metadata["compiler"]
        require(metadata["format"] == proof_environment.GEOLEAN_FORMAT
                and (inventory[compiler["relative_path"]]["sha256"], compiler["version"])
                == (archived["compiler_sha256"], companion["compiler_version"])
                and all(entry["sha256"] not in excluded | blocked for entry in inventory.values()
                        if entry["type"] == "file"), code + "_ENVIRONMENT")
        proof_environment.verify_tree(bundle / "data", metadata, tick=remaining)

        read = original_reader(discharge_original, excluded | blocked | source_pins, prefix=code)
        discharges = {pin: read(pin) for pin in discharge_pins}
        require(sum(map(len, (*payloads.values(), *attachments.values(), *discharges.values()))) <= MAX_TOTAL_BYTES,
                code + "_LIMIT")
        with TemporaryDirectory(prefix="scicert-empirical-proof-") as temporary:
            directory = Path(temporary)
            for name in ("source", "observations", "discharges", "output"):
                (directory / name).mkdir()
            (directory / "request.json").write_bytes(request_raw)
            input_files = {}
            for role, raw in payloads.items():
                name = Path("source") / (role + ".json")
                (directory / name).write_bytes(raw)
                input_files[name] = roles[role]
            for folder, materials in (("observations", attachments), ("discharges", discharges)):
                for pin, raw in materials.items():
                    require(_digest(pin), code + "_INPUTS")
                    name = Path(folder) / pin.removeprefix("sha256:")
                    (directory / name).write_bytes(raw)
                    input_files[name] = pin
            manifest_raw = _empirical_selected_inputs(request_raw, request, companion)
            (directory / "selected-inputs.json").write_bytes(manifest_raw)
            manifest_pin = raw_digest(manifest_raw)
            remaining()
            yield {"directory": directory, "output": directory / "output", "bundle": bundle, "runner": runner,
                   "deadline": deadline, "manifest_sha256": manifest_pin, "environment_metadata": metadata,
                   "input_files": input_files,
                   "forbidden_outputs": excluded | source_pins | set(discharge_pins) | {request_pin, manifest_pin}}

    def execute(self, request_raw, companion, prepared, *, discharge_original, blocked, artifact_directory):
        """Capture original outputs from one bounded local invocation for semantic review."""
        code = _CODE + "_EMPIRICAL_EXECUTION"
        with self.stage(request_raw, companion, prepared, discharge_original=discharge_original, blocked=blocked) as stage:
            runner, output, directory, bundle = (stage[role] for role in ("runner", "output", "directory", "bundle"))
            destination = Path(artifact_directory).resolve()
            require(all(not destination.is_relative_to(source) and not source.is_relative_to(destination)
                        for source in (directory, bundle, runner)), code + "_ARTIFACT_PATH")
            environment = companion["proof_environment_sha256"]

            def remaining():
                seconds = stage["deadline"] - monotonic()
                require(seconds > 0, "TIME_LIMIT")
                return seconds

            descriptor = os.open(output, os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY)
            try:
                _directory_entries(descriptor, set(), code + "_OUTPUT")
                before = os.fstat(descriptor)
                command = [str(runner), "--bundle", str(bundle), "--environment-sha256", environment,
                           "--request", str(directory / "request.json"), "--inputs", str(directory / "selected-inputs.json"),
                           "--inputs-sha256", stage["manifest_sha256"], "--destination", str(output)]
                result, _, elapsed_ns, termination = _compiler_process(
                    command, cwd=directory, environment={"PATH": os.defpath, "LC_ALL": "C"},
                    timeout=remaining(), diagnostic_limit=MAX_AXIOM_LOG_BYTES,
                )
                require(termination != "timeout", "TIME_LIMIT")
                require(termination != "diagnostic-limit", "RESOURCE_LIMIT", "GeoLean diagnostic byte limit exceeded")
                require(termination is None and result.returncode == 0, code + "_PROCESS")
                after = os.stat(output, follow_symlinks=False)
                require((before.st_dev, before.st_ino) == (after.st_dev, after.st_ino), code + "_OUTPUT")
                outputs = _read_empirical_outputs(descriptor, code + "_OUTPUT")
                output_pins = {role: {"sha256": raw_digest(raw), "bytes": len(raw)} for role, raw in outputs.items()}
                identities = {entry["sha256"] for entry in output_pins.values()}
                require(len(identities) == len(outputs) and identities.isdisjoint(stage["forbidden_outputs"] | blocked),
                        code + "_STALE_OUTPUT")
                require(raw_digest(_read_file(runner, MAX_ORIGINAL_BYTES, code + "_RUNNER")) == self.executable_sha256,
                        code + "_RUNNER_CHANGED")
                metadata = proof_environment.load_manifest(bundle / "manifest.json", environment)
                require(metadata == stage["environment_metadata"], code + "_ENVIRONMENT")
                proof_environment.verify_tree(bundle / "data", metadata, tick=remaining)
                for name, pin in stage["input_files"].items():
                    remaining()
                    require(raw_digest(_read_file(directory / name, MAX_ORIGINAL_BYTES, code + "_INPUTS")) == pin,
                            code + "_INPUTS_CHANGED", path=str(name))
                manifest_raw = _read_file(directory / "selected-inputs.json", LIMITS.bytes, code + "_INPUTS")
                require(raw_digest(_read_file(directory / "request.json", LIMITS.bytes, code + "_REQUEST"))
                        == raw_digest(request_raw) and raw_digest(manifest_raw) == stage["manifest_sha256"],
                        code + "_INPUTS_CHANGED")
                require(type(elapsed_ns) is int and 0 <= elapsed_ns <= self.seconds * 1_000_000_000,
                        code + "_ELAPSED")
                remaining()
            finally:
                os.close(descriptor)

        store = ContentStore(destination)
        request_pin = raw_digest(request_raw)
        require(store.put_attachment(request_raw) == request_pin and store.put_attachment(manifest_raw) == stage["manifest_sha256"],
                code + "_RETAIN")
        for role, raw in outputs.items():
            require(store.put_attachment(raw) == output_pins[role]["sha256"], code + "_RETAIN", path=role)
        capture = {
            "format": EMPIRICAL_REPLAY_CAPTURE, "status": "FRESH_EMPIRICAL_PROOF_OUTPUTS_CAPTURED",
            "request_sha256": request_pin, "return_sha256": companion["return_sha256"],
            "selected_inputs_sha256": stage["manifest_sha256"], "executable_sha256": self.executable_sha256,
            "checker_sha256": self.checker_sha256, "registry_sha256": self.registry_sha256,
            "proof_environment_sha256": environment, "observed_subprocess_elapsed_ns": elapsed_ns,
            "outputs": output_pins, "local_kernel_replay_established": False, "training_credit_authorized": False,
        }
        return {**capture, "capture_sha256": store.put_attachment(canonical(capture, LIMITS))}

    def audit_capture(self, request_raw, companion, *, capture_sha256, original, blocked):
        """Check the exact retained invocation artifacts and named audits before theorem-type verification."""
        from .scientific_chain_handoff import EMPIRICAL_PROOF_REQUEST, EMPIRICAL_PROOF_THEOREM

        code = _CODE + "_EMPIRICAL_AUDIT"
        require(type(request_raw) is bytes and 0 < len(request_raw) <= LIMITS.bytes, code + "_REQUEST")
        request = decode(request_raw, LIMITS)
        request_pin = raw_digest(request_raw)
        require(type(request) is dict and request.get("format") == EMPIRICAL_PROOF_REQUEST
                and canonical(request, LIMITS) == request_raw and companion["request_sha256"] == request_pin
                and companion["status"] == "AUTHENTICATED_EMPIRICAL_PROOF_RETURN"
                and companion["claims"]["target"]["declaration"] == EMPIRICAL_PROOF_THEOREM, code + "_REQUEST")
        closure = request["source_closure"]
        report_metadata = _empirical_selected_inputs(request_raw, request, companion)
        selected_inputs_pin = raw_digest(report_metadata)
        binding = {
            "request_sha256": request_pin, "return_sha256": companion["return_sha256"],
            "selected_inputs_sha256": selected_inputs_pin, "executable_sha256": self.executable_sha256,
            "checker_sha256": self.checker_sha256, "registry_sha256": self.registry_sha256,
            "proof_environment_sha256": closure["proof_environment_sha256"],
        }
        require(binding["proof_environment_sha256"] == companion["proof_environment_sha256"]
                and set(binding.values()).isdisjoint(blocked), code + "_BINDING")
        read = original_reader(original, blocked, prefix=code)
        raw = read(capture_sha256, LIMITS.bytes)
        capture = fields(decode(raw, LIMITS), (
            "format", "status", *_EMPIRICAL_BINDING, "observed_subprocess_elapsed_ns", "outputs",
            "local_kernel_replay_established", "training_credit_authorized",
        ), code + "_CAPTURE")
        elapsed = capture["observed_subprocess_elapsed_ns"]
        require(raw == canonical(capture, LIMITS) and capture["format"] == EMPIRICAL_REPLAY_CAPTURE
                and capture["status"] == "FRESH_EMPIRICAL_PROOF_OUTPUTS_CAPTURED"
                and all(capture[role] == pin for role, pin in binding.items())
                and type(self.seconds) is int and 0 < self.seconds <= 3600
                and type(elapsed) is int and 0 <= elapsed <= self.seconds * 1_000_000_000
                and capture["local_kernel_replay_established"] is capture["training_credit_authorized"] is False,
                code + "_CAPTURE")
        require(read(request_pin, LIMITS.bytes) == request_raw and read(selected_inputs_pin, LIMITS.bytes) == report_metadata,
                code + "_INPUTS")
        limits = {role: limit for role, limit in _EMPIRICAL_OUTPUTS.values()}
        inventory = fields(capture["outputs"], limits, code + "_OUTPUTS")
        pins = {}
        for role, limit in limits.items():
            entry = fields(inventory[role], ("sha256", "bytes"), code + "_OUTPUTS")
            require(_digest(entry["sha256"]) and type(entry["bytes"]) is int and 0 < entry["bytes"] <= limit,
                    code + "_OUTPUTS", path=role)
            pins[role] = entry["sha256"]
        forbidden = {capture_sha256, *binding.values(), closure["proof_report_sha256"], *closure["proof_originals"].values(),
                     *closure["original_roles"].values(), *companion["proof_artifacts"].values(),
                     *(row["sha256"] for row in closure["observations"]),
                     *(row["original_sha256"] for row in companion["premise_discharges"]), *blocked}
        require(len(set(pins.values())) == len(pins) and forbidden.isdisjoint(pins.values()), code + "_OUTPUTS")
        outputs = {role: read(pin, inventory[role]["bytes"]) for role, pin in pins.items()}
        require(all(len(raw) == inventory[role]["bytes"] for role, raw in outputs.items()), code + "_OUTPUTS")
        return _audit_empirical_outputs(outputs, pins, binding, capture_sha256, companion, blocked, code)

    def verify_theorem_types(self, request_raw, companion, *, capture_sha256, original, proposition_approval,
                             adopted_proposition_approval_sha256, blocked):
        """Recompile the audited proof and kernel-check the independently selected exact types."""
        code = _CODE + "_EMPIRICAL_TYPES"
        approved = empirical_proposition_approval(
            proposition_approval, adopted_proposition_approval_sha256,
            environment=companion["proof_environment_sha256"], blocked=blocked,
        )
        audited = self.audit_capture(request_raw, companion, capture_sha256=capture_sha256, original=original, blocked=blocked)
        wrapper, declarations = _empirical_theorem_types(request_raw, decode(request_raw, LIMITS), companion, code)
        captured_source_pin = audited["outputs"]["proof_source_sha256"]
        require({approved["module_source_sha256"], approved["module_object_sha256"]}.isdisjoint(audited["outputs"].values()),
                code + "_APPROVAL")
        read = original_reader(original, blocked, prefix=code)
        source = read(captured_source_pin)
        # As in the soundness review, only the verifier owns command elaboration.
        forbidden_commands = (b"skipKernelTC", b"#eval", b"#exit", b"run_cmd", b"run_tac", b"elab_rules",
                              b"commandElab", b"macro_rules", b"#scicert_bind_statement", b"initialize",
                              b"SciCertEmpiricalTargetType", b"SciCertEmpiricalPremiseType")
        require(all(marker not in source for marker in forbidden_commands), code + "_PROOF_SOURCE")
        bundle = self.bundle.resolve(strict=True)
        data = bundle / "data"
        environment_pin = approved["proof_environment_sha256"]
        metadata = proof_environment.load_manifest(bundle / "manifest.json", environment_pin)
        inventory = metadata["inventory"]
        library_path = "project/.lake/build/lib/lean"
        compiler_relative = metadata["compiler"]["relative_path"]
        compiler = data / compiler_relative
        require(metadata["format"] == proof_environment.GEOLEAN_FORMAT and inventory[compiler_relative]["sha256"]
                == companion["proof_artifacts"]["compiler_sha256"] and inventory[compiler_relative]["sha256"] not in blocked
                and inventory.get(f"project/lean/{_EMPIRICAL_PROPOSITION_PATH}.lean", {}).get("sha256")
                == approved["module_source_sha256"]
                and inventory.get(f"{library_path}/{_EMPIRICAL_PROPOSITION_PATH}.olean", {}).get("sha256")
                == approved["module_object_sha256"], code + "_ENVIRONMENT")
        require(all(row.get("sha256") not in blocked for row in inventory.values()), code + "_RESTRICTED")
        deadline = monotonic() + self.seconds

        def remaining():
            seconds = deadline - monotonic()
            require(seconds > 0, "TIME_LIMIT")
            return seconds

        proof_environment.verify_tree(data, metadata, tick=remaining)
        package_libraries = sorted(data / name for name, row in inventory.items()
                                   if row["type"] == "directory" and name.startswith("project/.lake/packages/")
                                   and name.endswith("/.lake/build/lib/lean"))
        with TemporaryDirectory(prefix="scicert-empirical-types-") as temporary:
            directory = Path(temporary)
            proof_source, proof_object, wrapper_path = (directory / name for name in ("Proof.lean", "Proof.olean", "Types.lean"))
            proof_source.write_bytes(source)
            wrapper_path.write_bytes(wrapper)
            environment = {"PATH": os.defpath, "LC_ALL": "C", "LEAN_SYSROOT": str(compiler.parent.parent),
                           "LEAN_PATH": os.pathsep.join(map(str, (directory, data / library_path, *package_libraries)))}

            def compile_source(arguments, failure):
                command = [str(compiler), "-j", "1", "-D", "debug.skipKernelTC=false", *arguments]
                result, _, _, termination = _compiler_process(
                    command, cwd=directory, environment=environment, timeout=remaining(), diagnostic_limit=MAX_AXIOM_LOG_BYTES,
                )
                require(termination != "timeout", "TIME_LIMIT")
                require(termination != "diagnostic-limit", "RESOURCE_LIMIT")
                require(termination is None and result.returncode == 0, code + failure)
                return result.stdout + result.stderr

            compile_source(("-o", proof_object.name, proof_source.name), "_COMPILATION")
            fresh_object = raw_digest(_read_file(proof_object, MAX_ORIGINAL_BYTES, code + "_OBJECT"))
            require(fresh_object not in blocked, code + "_RESTRICTED")
            diagnostics = compile_source((wrapper_path.name,), "_MISMATCH")
            require(raw_digest(_read_file(proof_object, MAX_ORIGINAL_BYTES, code + "_OBJECT")) == fresh_object
                    and _read_file(proof_source, MAX_ORIGINAL_BYTES, code + "_SOURCE") == source
                    and _read_file(wrapper_path, MAX_ORIGINAL_BYTES, code + "_SOURCE") == wrapper, code + "_ORIGINALS")
        audit = {}
        for role, (theorem, generated) in declarations.items():
            theorem_audit, generated_audit = (audit_declaration(diagnostics, name) for name in (theorem, generated))
            require(theorem_audit["passed"] and generated_audit["passed"]
                    and len(axiom_reports(diagnostics, theorem)) == len(axiom_reports(diagnostics, generated)) == 1,
                    code + "_AXIOMS", path=role)
            audit[role] = {"declaration": theorem, "wrapper": generated, "theorem_audit": theorem_audit,
                           "wrapper_audit": generated_audit}
        require(proof_environment.load_manifest(bundle / "manifest.json", environment_pin) == metadata, code + "_ENVIRONMENT")
        proof_environment.verify_tree(data, metadata, tick=remaining)
        return {**audited, "status": "VERIFIER_OWNED_EMPIRICAL_THEOREM_TYPES_CHECKED",
                "proposition_approval_sha256": adopted_proposition_approval_sha256,
                "type_binding_source_sha256": raw_digest(wrapper), "recompiled_proof_object_sha256": fresh_object,
                "theorem_type_audits": audit, "local_kernel_replay_established": True}


def _read_empirical_outputs(descriptor, code):
    metadata = _directory_entries(descriptor, _EMPIRICAL_OUTPUTS.keys(), code)
    outputs = {}
    for name, (role, limit) in _EMPIRICAL_OUTPUTS.items():
        size = metadata[name].st_size
        require(0 < size <= limit, code, path=name)
        with _open_original(descriptor, name, metadata[name], code) as stream:
            raw = stream.read(size + 1)
        require(len(raw) == size, code, path=name)
        outputs[role] = raw
    _require_same_entries(descriptor, metadata, code)
    return outputs


def _audit_empirical_outputs(outputs, pins, binding, capture_pin, companion, blocked, code):
    raw = outputs["receipt_sha256"]
    receipt = fields(decode(raw, LIMITS), (
        "format", "status", "exit_code", *_EMPIRICAL_BINDING, "compiler_sha256", "compiler_execution_sha256",
        "claims", "named_axiom_audits", *(role for role in pins if role != "receipt_sha256"),
    ), code + "_RECEIPT")
    compiler = companion["proof_artifacts"]["compiler_sha256"]
    require(receipt["format"] == EMPIRICAL_REPLAY_RECEIPT and raw == canonical(receipt, LIMITS)
            and receipt["status"] == "COMPLETED" and type(receipt["exit_code"]) is int and receipt["exit_code"] == 0
            and receipt["compiler_sha256"] == compiler and all(receipt[role] == pin for role, pin in binding.items())
            and all(receipt[role] == pin for role, pin in pins.items() if role != "receipt_sha256")
            and receipt["claims"] == companion["claims"], code + "_RECEIPT")
    execution = receipt["compiler_execution_sha256"]
    require(_digest(execution) and execution not in blocked, code + "_EXECUTION")
    roster = fields(decode(outputs["compiler_executions_sha256"], LIMITS), (execution,), code + "_EXECUTION")
    log = outputs["axiom_log_sha256"]
    try:
        diagnostics = log.decode("utf-8", errors="strict")
    except UnicodeDecodeError as error:
        raise VerificationError(code + "_AXIOMS") from error
    _compiler_execution(roster, execution, "input", {"compiler_sha256": compiler, **binding},
                        pins["proof_source_sha256"], pins["proof_object_sha256"], diagnostics)
    audits = named_axiom_audits(pins["axiom_log_sha256"], receipt["named_axiom_audits"], receipt["claims"],
                              lambda pin, limit: log, prefix=code)
    return {"status": "EMPIRICAL_PROOF_ARTIFACTS_AUDITED", "capture_sha256": capture_pin, **binding,
            "outputs": pins, "compiler_execution_sha256": execution, "named_axiom_audits": audits,
            "local_kernel_replay_established": False, "training_credit_authorized": False}


def _compiler_execution(executions, pin, kind, signed, source, object_, diagnostics):
    code = _CODE + "_EXECUTION"
    require(_digest(pin) and type(diagnostics) is str and len(diagnostics) <= MAX_AXIOM_LOG_BYTES, code)
    record = executions.get(pin)
    require(type(record) is dict, code)
    identity = {key: value for key, value in record.items() if key != "execution_sha256"}
    identity_bytes = json.dumps(identity, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")
    require(raw_digest(identity_bytes) == pin and identity.get("kind") == kind
            and type(identity.get("returncode")) is int and identity["returncode"] == 0
            and identity.get("timed_out") is False and all(identity.get(role) == expected for role, expected in (
                ("compiler_sha256", signed["compiler_sha256"]),
                ("environment_sha256", signed["proof_environment_sha256"]),
                ("source_sha256", source), ("object_sha256", object_),
                ("diagnostics_sha256", raw_digest(diagnostics.encode("utf-8"))),
            )), code)


def _check_import_closure(kernel, executions, input_pin, signed, blocked):
    code = _CODE + "_IMPORT_CLOSURE"
    imports = signed["approved_imports"]
    expected_sources = {name.replace(".", "/") + ".lean": entry["source_sha256"]
                        for name, entry in imports.items()}
    require(kernel.get("method_sources") == expected_sources, code)
    library = kernel.get("owned_library")
    require(type(library) is dict and library.get("format") == "geolean-owned-library/0.1"
            and library.get("origin") == library.get("build_origin") == "fresh-local-build"
            and library.get("compiled_imports_in_tcb") is True
            and library.get("input_proof_reused") is False and library.get("host_pin") is None
            and all(type(library.get(key)) is int and library[key] == len(imports)
                    for key in ("modules", "requested_modules", "fresh_compilations")), code)
    rows = kernel.get("method_compilations")
    pins = library.get("compiler_execution_sha256s")
    require(type(rows) is list and type(pins) is list and len(rows) == len(pins) == len(imports)
            and all(map(_digest, pins)) and len(set(pins)) == len(pins)
            and set(executions) == {input_pin, *pins} and blocked.isdisjoint(pins), code)
    fresh = {}
    for row, pin in zip(rows, pins, strict=True):
        require(type(row) is dict and type(row.get("module")) is str
                and row["module"] in imports and row["module"] not in fresh, code)
        name = row["module"]
        entry = imports[name]
        source, object_ = entry["source_sha256"], row.get("object_sha256")
        require(row.get("source_sha256") == source and _digest(object_) and object_ not in blocked
                and row.get("accepted") is row.get("freshly_compiled") is True
                and row.get("compilation_origin") == "fresh-local-build"
                and type(row.get("exit_code")) is int and row["exit_code"] == 0, code, path=name)
        _compiler_execution(executions, pin, "method", signed, source, object_, row.get("diagnostics"))
        fresh[name] = {"source_sha256": source, "object_sha256": object_, "execution_sha256": pin}
    manifest_pin = library.get("manifest_sha256")
    require(fresh.keys() == imports.keys() and _digest(manifest_pin) and manifest_pin not in blocked, code)
    return {"fresh_imports": fresh, "fresh_library_manifest_sha256": manifest_pin}


def _verify_import_originals(closure, signed, original):
    code = _CODE + "_IMPORT_CLOSURE"
    manifest_pin = closure["fresh_library_manifest_sha256"]
    manifest_raw = original(manifest_pin, LIMITS.bytes)
    manifest = fields(decode(manifest_raw, LIMITS), ("format", "binding", "objects", "compilations"), code)
    modules = closure["fresh_imports"]
    binding = fields(manifest["binding"], ("checker_build", "registry", "base_environment", "compiler_sha256",
                                           "process_command", "modules", "method_audits", "sources"), code)
    require(manifest["format"] == "geolean-owned-library/0.1"
            and binding["base_environment"] == signed["proof_environment_sha256"]
            and binding["compiler_sha256"] == signed["compiler_sha256"]
            and binding["checker_build"] == closure["checker_build"] and binding["registry"] == closure["registry"]
            and binding["modules"] == list(modules) and binding["sources"] == {
                name: entry["source_sha256"] for name, entry in modules.items()
            }, code)
    objects = fields(manifest["objects"], modules, code)
    compilations = manifest["compilations"]
    require(type(compilations) is list and len(compilations) == len(modules), code)
    for (name, row), compiled in zip(modules.items(), compilations, strict=True):
        entry = fields(objects[name], ("sha256", "bytes"), code)
        require(entry["sha256"] == row["object_sha256"] and type(entry["bytes"]) is int
                and 0 < entry["bytes"] <= MAX_ORIGINAL_BYTES, code, path=name)
        fields(compiled, ("module", "compiler", "source_sha256", "object_sha256",
                          "accepted", "exit_code", "diagnostics_b64"), code)
        require(compiled["module"] == name and compiled["accepted"] is True
                and type(compiled["exit_code"]) is int and compiled["exit_code"] == 0
                and compiled["source_sha256"] == row["source_sha256"]
                and compiled["object_sha256"] == row["object_sha256"], code, path=name)
        original(row["source_sha256"], MAX_ORIGINAL_BYTES)
        object_ = original(row["object_sha256"], entry["bytes"])
        require(len(object_) == entry["bytes"], code, path=name)


def _retain_import_closure(root, closure, signed, store, tick):
    code = _CODE + "_IMPORT_CLOSURE"
    require(root.is_dir() and not root.is_symlink(), code)
    reader = HostOriginals(root, diagnostic_prefix=code)
    used = 0

    def original(pin, limit):
        nonlocal used
        tick()
        path = "attachment/" + pin[7:9] + "/" + pin[9:]
        raw = reader.read({"path": path, "sha256": pin}, limit=min(limit, MAX_TOTAL_BYTES - used))
        used += len(raw)
        require(store.put_attachment(raw) == pin, code)
        return raw

    _verify_import_originals(closure, signed, original)


def _check_replay(outputs, expected, attachments, signed, expected_report, checker, registry, blocked):
    # GeoLean retains fractional process times outside the scientific projection.
    try:
        receipt = json.loads(outputs["receipt_sha256"], object_pairs_hook=_pairs,
                             parse_int=_integer, parse_constant=_float)
    except (ValueError, RecursionError) as error:
        raise VerificationError(_CODE + "_RECEIPT") from error
    fields(receipt, ("format", "inputs", "attachments", "theorem", "refused", "report", "proof_scope",
                     "report_sha256", "kernel_evidence"), _CODE + "_RECEIPT")
    require(receipt["format"] == _NATIVE_RESULT and receipt["proof_scope"] == _NATIVE_SCOPE
            and receipt["theorem"] == THEOREM and receipt["refused"] is False, _CODE + "_RECEIPT")
    require(receipt["inputs"] == expected and canonical(receipt["attachments"], LIMITS) == canonical(
        {pin: len(raw) for pin, raw in attachments.items()}, LIMITS,
    ), _CODE + "_INPUTS")
    report = canonical(receipt["report"], LIMITS)
    report_pin = raw_digest(report)
    require(report == canonical(expected_report, LIMITS) and report_pin == receipt["report_sha256"],
            _CODE + "_REPORT_MISMATCH")
    kernel = receipt["kernel_evidence"]
    require(type(kernel) is dict and all(kernel.get(role) is True for role in (
        "accepted", "kernel_checked", "per_input_kernel_proof",
    )) and (kernel.get("checker_build"), kernel.get("registry")) == (checker, registry), _CODE + "_KERNEL")
    pins = {role: raw_digest(raw) for role, raw in outputs.items()}
    require(all(kernel.get(role) == pins[role] for role in ("proof_source_sha256", "proof_object_sha256")),
            _CODE + "_ARTIFACTS")
    command, environment = kernel.get("input_command"), kernel.get("proof_environment")
    require(type(command) is dict and type(command.get("returncode")) is int and command["returncode"] == 0
            and command.get("compiler_sha256") == signed["compiler_sha256"] and type(environment) is dict
            and environment.get("manifest_sha256") == signed["proof_environment_sha256"], _CODE + "_ENVIRONMENT")
    diagnostics = kernel.get("input_diagnostics")
    require(type(diagnostics) is str and len(diagnostics) <= MAX_AXIOM_LOG_BYTES, _CODE + "_AXIOMS")
    try:
        executions = json.loads(outputs["compiler_executions_sha256"], object_pairs_hook=_pairs,
                                parse_int=_integer, parse_float=_float, parse_constant=_float)
    except (ValueError, RecursionError) as error:
        raise VerificationError(_CODE + "_EXECUTION") from error
    require(type(executions) is list and all(type(row) is dict for row in executions), _CODE + "_EXECUTION")
    require(all(_digest(row.get("execution_sha256")) for row in executions), _CODE + "_EXECUTION")
    execution_roster = {row["execution_sha256"]: row for row in executions}
    require(len(execution_roster) == len(executions), _CODE + "_EXECUTION")
    execution_pin = kernel.get("compiler_execution_sha256")
    _compiler_execution(execution_roster, execution_pin, "input", signed,
                        pins["proof_source_sha256"], pins["proof_object_sha256"], diagnostics)
    closure = (_check_import_closure(kernel, execution_roster, execution_pin, signed, blocked)
               if "approved_imports" in signed else {})
    printed = [line[len(_REPORT_PREFIX):] for line in diagnostics.splitlines() if line.startswith(_REPORT_PREFIX)]
    require(len(printed) == 1 and canonical(decode(printed[0].encode("utf-8"), LIMITS), LIMITS) == report,
            _CODE + "_REPORT_MISMATCH")
    reports = kernel.get("input_audits")
    legacy_names = {THEOREM}
    full_names = legacy_names.union(ROLE_THEOREMS.values())
    require(type(reports) is dict and reports.keys() in (legacy_names, full_names), _CODE + "_AXIOMS")
    extra_names = full_names - reports.keys()
    require(all(not axiom_reports(diagnostics, name) for name in extra_names), _CODE + "_AXIOMS")
    for name, reported in reports.items():
        require(reported == audit_declaration(diagnostics, name) and reported["passed"]
                and len(axiom_reports(diagnostics, name)) == 1, _CODE + "_AXIOMS", path=name)
    # An independently selected role roster requires a fresh audit of every role.
    claims = signed.get("claims", {})
    require(ROLE_THEOREMS.keys().isdisjoint(claims) or reports.keys() == full_names, _CODE + "_AXIOMS")
    roles = ({"role_axiom_audits": {role: {"declaration": theorem, **reports[theorem]}
                                  for role, theorem in ROLE_THEOREMS.items()}}
             if reports.keys() == full_names else {})
    require(len(set(pins.values())) == len(pins) and blocked.isdisjoint({report_pin, execution_pin, *pins.values()}),
            _CODE + "_RESTRICTED")
    return {**pins, "compiler_execution_sha256": execution_pin, "canonical_report_sha256": report_pin,
            "theorem": THEOREM, "axiom_audit": reports[THEOREM], **roles, **closure}


@dataclass(frozen=True)
class ScientificChainGeoLeanInstallation:
    """Host-selected replay executable, checker and independently approved environment."""

    executable: Path
    executable_sha256: str
    checker_sha256: str
    registry_sha256: str
    bundle: Path
    artifact_directory: Path
    seconds: int = 240

    def replay(self, prepared, signed, expected_report, *, blocked):
        require(type(self.seconds) is int and 0 < self.seconds <= 3600, _CODE + "_TIMEOUT")
        deadline = monotonic() + self.seconds

        def remaining():
            seconds = deadline - monotonic()
            require(seconds > 0, "TIME_LIMIT")
            return seconds

        roots = {self.executable_sha256, self.checker_sha256, self.registry_sha256}
        require(len(roots) == 3 and all(map(_digest, roots)) and roots.isdisjoint(blocked), _CODE + "_RUNNER")
        bundle, runner = Path(self.bundle).resolve(strict=True), Path(self.executable).resolve(strict=True)
        manifest_path = bundle / "manifest.json"
        environment = signed["proof_environment_sha256"]
        manifest = proof_environment.load_manifest(manifest_path, environment)
        inventory = manifest["inventory"]
        require(manifest["format"] == proof_environment.GEOLEAN_FORMAT
                and inventory[manifest["compiler"]["relative_path"]]["sha256"] == signed["compiler_sha256"]
                and manifest["compiler"]["version"] == signed["compiler_version"], _CODE + "_ENVIRONMENT")
        retained = {signed[role] for role in (
            "proof_source_sha256", "proof_object_sha256", "proof_report_sha256", "axiom_log_sha256", "replay_sha256",
        )}
        installed = {entry["sha256"] for entry in inventory.values() if entry["type"] == "file"}
        require(installed.isdisjoint(blocked | retained) and self.executable_sha256 not in retained,
                _CODE + "_RESTRICTED")
        require(os.access(runner, os.X_OK)
                and raw_digest(_read_file(runner, MAX_ORIGINAL_BYTES, _CODE + "_RUNNER")) == self.executable_sha256,
                _CODE + "_RUNNER")
        proof_environment.verify_tree(bundle / "data", manifest, tick=remaining)
        originals, expected, attachments = (prepared[role] for role in ("inputs", "expected", "attachments"))
        require(set(originals) == set(expected) == set(_ROLES)
                and all(raw_digest(originals[role]) == expected[role] for role in _ROLES)
                and all(raw_digest(raw) == pin for pin, raw in attachments.items()), _CODE + "_INPUTS")
        require(retained.isdisjoint({*expected.values(), *attachments}) and blocked.isdisjoint({
            *expected.values(), *attachments,
        }), _CODE + "_RESTRICTED")

        with TemporaryDirectory(prefix="scicert-scientific-chain-") as folder:
            stage = Path(folder)
            output = stage / "fresh"
            command = [str(runner), "--bundle", str(bundle), "--environment-sha256", environment,
                       "--destination", str(output)]
            if "approved_imports" in signed:
                command.append("--retain-imports")
            for role in _ROLES:
                path = stage / f"{role}.json"
                path.write_bytes(originals[role])
                command.extend((f"--{role}", str(path), f"--{role}-sha256", expected[role]))
            for pin, raw in sorted(attachments.items()):
                path = stage / pin.removeprefix("sha256:")
                path.write_bytes(raw)
                command.extend(("--attachment", pin, str(path)))
            seconds = remaining()
            require(seconds >= 2, "TIME_LIMIT")
            command.extend(("--seconds", str(int(seconds) - 1)))
            result, _, _, termination = _compiler_process(
                command, cwd=stage, environment={"PATH": os.defpath, "LC_ALL": "C"},
                timeout=seconds, diagnostic_limit=MAX_AXIOM_LOG_BYTES,
            )
            require(termination != "timeout", "TIME_LIMIT")
            require(termination != "diagnostic-limit", "RESOURCE_LIMIT", "GeoLean diagnostic byte limit exceeded")
            if result.returncode != 0:
                resource = result.stderr.partition(":")[0]
                require(resource not in RESOURCE_CODES, resource, result.stderr[-2000:])
            require(termination is None and result.returncode == 0, _CODE + "_PROCESS", termination or result.stderr[-2000:])
            require(output.is_dir() and not output.is_symlink(), _CODE + "_OUTPUT")
            outputs = {role: _read_file(output / name, limit, _CODE + "_OUTPUT")
                       for name, (role, limit) in _FILES.items()}

            require(raw_digest(_read_file(runner, MAX_ORIGINAL_BYTES, _CODE + "_RUNNER")) == self.executable_sha256,
                    _CODE + "_RUNNER_CHANGED")
            require(proof_environment.load_manifest(manifest_path, environment) == manifest, _CODE + "_ENVIRONMENT")
            proof_environment.verify_tree(bundle / "data", manifest, tick=remaining)
            receipt = _check_replay(outputs, expected, attachments, signed, expected_report,
                                    self.checker_sha256, self.registry_sha256, blocked)
            store = ContentStore(Path(self.artifact_directory))
            if "approved_imports" in signed:
                _retain_import_closure(output / "imports", {
                    **receipt, "checker_build": self.checker_sha256, "registry": self.registry_sha256,
                }, signed, store, remaining)
        for role, raw in outputs.items():
            require(store.put_attachment(raw) == receipt[role], _CODE + "_RETAIN", path=role)
        return {"format": FORMAT, "status": "VERIFIER_OWNED_CONDITIONAL_REPLAY_CHECKED", **receipt,
                "runner_sha256": self.executable_sha256, "checker_build": self.checker_sha256,
                "registry": self.registry_sha256, "proof_environment_sha256": environment,
                "compiler_sha256": signed["compiler_sha256"]}
