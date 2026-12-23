"""Installed ingress and native replay for the versioned model-target graph.

Host checks cover exact bytes, native object identities, typed references and
root/request composition. They never replace the native mathematical certifier.
The native backend uses only an independently selected owned source profile.
"""
from __future__ import annotations

import copy
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from dataclasses import dataclass
from importlib.resources import files
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

from ..core.budget import Budget
from ..core.codec import DOMAIN, canonical, digest, ingress, raw_digest
from ..core.errors import VerificationError, require
from ..core.identity import build_identity, registry_identity
from ..core.lean_bridge import LeanInstallation

FORMAT = "scicert-model-proof-program/0.1"
PROFILE = "model-proof-program/v1"
MAX_NODES = 256
MAX_ROOTS = 64
FORMULA_DEPTH = 256
NATIVE_MODULES = 187
NATIVE_AUDITS = 39
PACKAGE = Path(str(files("scicert"))).resolve()
NATIVE_COHORT_MANIFEST = PACKAGE / "spec/model-graph-native.json"
DEFAULT_MODEL_GRAPH_PROFILE = PACKAGE / "proofs/semantic-bridge/model-mean"
MODEL_GRAPH_EXAMPLE_PROGRAM = PACKAGE / "spec/model-graph-example-program.json"
MODEL_GRAPH_EXAMPLE_REQUEST = PACKAGE / "spec/model-graph-example-request.json"
MODEL_GRAPH_EXAMPLE_APPROVAL = PACKAGE / "spec/model-graph-example-approval.json"


class _BoundedLeanReplay:
    """Source/environment-bound compilation aid; never independent evidence."""

    FORMAT = "scicert-bounded-lean-replay/0.1"

    def __init__(self, installation, cache_root, environment_digest):
        self.installation = installation
        self.cache_root = cache_root.absolute() if cache_root else None
        self.environment_digest = environment_digest
        self.hits = 0
        self.misses = 0
        if self.cache_root is not None:
            require(not self.cache_root.is_symlink(), "MODEL_GRAPH_REPLAY_CACHE_INTEGRITY")
            (self.cache_root / "objects").mkdir(parents=True, exist_ok=True)
            (self.cache_root / "records").mkdir(parents=True, exist_ok=True)

    def _paths(self, source):
        key = raw_digest(str(source.resolve()).encode()).split(":", 1)[1]
        return (self.cache_root / "objects" / (key + ".olean"),
                self.cache_root / "records" / (key + ".json"))

    def _hit(self, source, output, source_digest):
        object_path, record_path = self._paths(source)
        if not record_path.is_file() or record_path.is_symlink():
            return None
        try:
            saved = json.loads(record_path.read_text())
            expected = {
                "format": self.FORMAT,
                "source": str(source.resolve()),
                "source_sha256": source_digest,
                "compiler": self.installation.version,
                "compiler_sha256": raw_digest(self.installation.compiler.read_bytes()),
                "environment_manifest_sha256": self.environment_digest,
            }
            if any(saved.get(key) != value for key, value in expected.items()):
                return None
            if saved["record"]["outcome"] != "ACCEPTED":
                return None
            if object_path.is_symlink() or raw_digest(object_path.read_bytes()) != saved["object_sha256"]:
                return None
            output.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(object_path, output)
            require(raw_digest(output.read_bytes()) == saved["object_sha256"],
                    "MODEL_GRAPH_REPLAY_CACHE_INTEGRITY")
        except (OSError, ValueError, KeyError, TypeError, json.JSONDecodeError):
            return None
        self.hits += 1
        return dict(saved["record"], replay_cache_hit=True)

    def compile(self, folder, name, timeout):
        source = folder / (name + ".lean")
        output = self.installation.library_cache / (name + ".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        source_digest = raw_digest(source.read_bytes())
        if self.cache_root is not None:
            cached = self._hit(source, output, source_digest)
            if cached is not None:
                return cached
        self.misses += 1
        started = time.monotonic()
        try:
            run = subprocess.run(
                [str(self.installation.compiler), "-j", "1", "-o", str(output), str(source)],
                cwd=folder, env=self.installation.environment(), text=True,
                capture_output=True, timeout=timeout)
            diagnostic = run.stdout + run.stderr
            found = re.findall(r"depends on axioms: \[(.*?)\]", diagnostic, re.S)
            axioms = sorted({item.strip() for group in found for item in group.split(",") if item.strip()})
            outcome = ("PROCESS_FAILURE" if run.returncode < 0 else
                       "COMPILATION_REJECTED" if run.returncode else
                       "AXIOM_POLICY" if not set(axioms) <= {"propext", "Classical.choice", "Quot.sound"} else
                       "ACCEPTED")
            record = {"module": name, "outcome": outcome, "exit_code": run.returncode,
                      "axioms": axioms, "diagnostics": diagnostic}
        except subprocess.TimeoutExpired:
            record = {"module": name, "outcome": "TIME_LIMIT"}
        record.update(elapsed_seconds=round(time.monotonic() - started, 3),
                      source_sha256=source_digest, replay_cache_hit=False)
        if self.cache_root is not None and record["outcome"] == "ACCEPTED":
            object_path, record_path = self._paths(source)
            object_temporary = object_path.with_suffix(".tmp")
            record_temporary = record_path.with_suffix(".tmp")
            shutil.copyfile(output, object_temporary)
            os.replace(object_temporary, object_path)
            saved = {
                "format": self.FORMAT,
                "source": str(source.resolve()),
                "source_sha256": source_digest,
                "object_sha256": raw_digest(object_path.read_bytes()),
                "compiler": self.installation.version,
                "compiler_sha256": raw_digest(self.installation.compiler.read_bytes()),
                "environment_manifest_sha256": self.environment_digest,
                "record": record,
            }
            record_temporary.write_text(json.dumps(saved, indent=2) + "\n")
            os.replace(record_temporary, record_path)
        return record

    def receipt(self):
        return {
            "format": self.FORMAT,
            "enabled": self.cache_root is not None,
            "cache_hits": self.hits,
            "fresh_compilations": self.misses,
            "source_and_environment_bound": True,
            "object_integrity_checked_on_every_hit": True,
            "independent_evidence": False,
        }


def fields(value, names, code="MODEL_GRAPH_FIELDS"):
    require(type(value) is dict and set(value) == set(names), code)
    return value


def identity(value):
    require(type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None,
            "MODEL_GRAPH_DIGEST")
    return value


def reference(value, kind="certificate", version="0.5"):
    fields(value, ["digest", "kind", "schema_version"], "MODEL_GRAPH_REFERENCE")
    identity(value["digest"])
    require(value["kind"] == kind and value["schema_version"] == version,
            "MODEL_GRAPH_REFERENCE_TYPE")
    return value


def formula(value, budget, depth=FORMULA_DEPTH):
    budget.tick()
    require(depth > 0 and type(value) is dict and type(value.get("tag")) is str,
            "MODEL_GRAPH_FORMULA")
    tag = value["tag"]
    if tag in {"true", "false"}:
        fields(value, ["tag"], "MODEL_GRAPH_FORMULA")
    elif tag in {"and", "implies"}:
        fields(value, ["tag", "left", "right"], "MODEL_GRAPH_FORMULA")
        formula(value["left"], budget, depth - 1)
        formula(value["right"], budget, depth - 1)
    else:
        require(tag == "atom" and type(value.get("profile")) is str,
                "MODEL_GRAPH_FORMULA")
        if value["profile"] in {"model-output/v1", "model-mean/v1"}:
            fields(value, ["goal", "profile", "tag"], "MODEL_GRAPH_FORMULA")
            require(type(value["goal"]) is dict, "MODEL_GRAPH_GOAL")
    return value


def rule_premises(rule):
    """Return the native rule's ordered certificate premises after typing it."""
    require(type(rule) is dict and type(rule.get("method")) is str,
            "UNSUPPORTED_MODEL_GRAPH_RULE")
    method = rule["method"]
    names = {
        "base-source/v1": ["source"],
        "model-output/v1": ["witness"],
        "model-mean/v1": ["zero", "one", "witness"],
        "assume/v1": ["assumption"],
        "and-intro/v1": ["first", "second"],
        "and-left/v1": ["source"],
        "and-right/v1": ["source"],
        "implies-apply/v1": ["argument", "implication"],
        "implies-intro/v1": ["assumption", "source"],
        "false-elim/v1": ["source"],
        "cut/v1": ["assumption", "replacement", "source"],
        "validate/v1": ["check", "source"],
        "truth/v1": [],
    }
    require(method in names, "UNSUPPORTED_MODEL_GRAPH_RULE")
    fields(rule, ["method", *names[method]], "MODEL_GRAPH_RULE_FIELDS")
    if method == "base-source/v1":
        reference(rule["source"], version="0.4")
        return []
    if method == "model-mean/v1":
        premises = [reference(rule["zero"]), reference(rule["one"])]
        require(type(rule["witness"]) is dict, "MODEL_GRAPH_WITNESS")
        return premises
    if method == "model-output/v1":
        require(type(rule["witness"]) is dict, "MODEL_GRAPH_WITNESS")
        return []
    premise_names = {
        "and-intro/v1": ["first", "second"],
        "and-left/v1": ["source"],
        "and-right/v1": ["source"],
        "implies-apply/v1": ["implication", "argument"],
        "implies-intro/v1": ["source"],
        "false-elim/v1": ["source"],
        "cut/v1": ["source", "replacement"],
        "validate/v1": ["source", "check"],
    }.get(method, [])
    return [reference(rule[name]) for name in premise_names]


def node_entry(conclusion, rule):
    """Construct one schema-0.5 native entry without asserting its truth."""
    premises = rule_premises(rule)
    value = {
        "kind": "certificate",
        "schema_version": "0.5",
        "payload": {
            "conclusion": copy.deepcopy(conclusion),
            "premises": copy.deepcopy(premises),
            "rule": copy.deepcopy(rule),
        },
    }
    return {"digest": digest(value), "object": value}


@dataclass(frozen=True)
class Inventory:
    packet: bytes
    document: dict
    nodes: tuple
    roots: tuple

    def reference(self, entry):
        return {
            "digest": entry["digest"],
            "kind": entry["object"]["kind"],
            "schema_version": entry["object"]["schema_version"],
        }


@dataclass(frozen=True)
class Program:
    inventory: Inventory
    request_bytes: bytes
    request: dict
    selected: dict

    @property
    def source_digest(self):
        return raw_digest(self.inventory.packet)

    @property
    def request_digest(self):
        return raw_digest(self.request_bytes)


def inventory(packet, budget=None):
    budget = budget or Budget()
    packet = packet if type(packet) is bytes else canonical(packet, budget.limits)
    document = fields(ingress(packet, budget.limits),
                      ["base", "format", "nodes", "roots"], "MODEL_GRAPH_PROGRAM_FIELDS")
    require(document["format"] == FORMAT, "MODEL_GRAPH_FORMAT")
    nodes, roots = document["nodes"], document["roots"]
    require(type(nodes) is list and 0 < len(nodes) <= MAX_NODES and
            type(roots) is list and 0 < len(roots) <= MAX_ROOTS,
            "MODEL_GRAPH_CAPACITY")
    base = document["base"]
    if base is not None:
        fields(base, ["program", "request"], "MODEL_GRAPH_BASE_FIELDS")
        require(type(base["program"]) is dict and type(base["request"]) is dict,
                "MODEL_GRAPH_BASE_FIELDS")
    previous = {}
    checked = []
    for entry in nodes:
        budget.tick()
        fields(entry, ["digest", "object"], "MODEL_GRAPH_ENTRY")
        identity(entry["digest"])
        require(entry["digest"] not in previous, "MODEL_GRAPH_DUPLICATE_OBJECT")
        obj = fields(entry["object"], ["kind", "schema_version", "payload"],
                     "MODEL_GRAPH_OBJECT")
        require(obj["kind"] == "certificate" and obj["schema_version"] == "0.5",
                "MODEL_GRAPH_OBJECT_TYPE")
        require(digest(obj, budget.limits) == entry["digest"], "HASH_MISMATCH")
        payload = fields(obj["payload"], ["conclusion", "premises", "rule"],
                         "MODEL_GRAPH_NODE_FIELDS")
        formula(payload["conclusion"], budget)
        expected = rule_premises(payload["rule"])
        require(type(payload["premises"]) is list and payload["premises"] == expected,
                "MODEL_GRAPH_PREMISES")
        for premise in expected:
            require(previous.get(premise["digest"]) == premise,
                    "MODEL_GRAPH_FORWARD_OR_FOREIGN_PREMISE")
        ref = {
            "digest": entry["digest"],
            "kind": "certificate",
            "schema_version": "0.5",
        }
        previous[entry["digest"]] = ref
        checked.append(entry)
    resolved = []
    for root in roots:
        ref = reference(root)
        require(previous.get(ref["digest"]) == ref, "MODEL_GRAPH_UNKNOWN_ROOT")
        resolved.append(ref)
    return Inventory(packet, document, tuple(checked), tuple(resolved))


def elaborate(packet, request, budget=None):
    budget = budget or Budget()
    graph = inventory(packet, budget)
    require(request is not None, "MODEL_GRAPH_REQUEST_REQUIRED")
    request_bytes = request if type(request) is bytes else canonical(request, budget.limits)
    goal = fields(ingress(request_bytes, budget.limits), ["claim", "expected", "index"],
                  "MODEL_GRAPH_REQUEST_FIELDS")
    require(type(goal["index"]) is int and 0 <= goal["index"] < len(graph.roots),
            "MODEL_GRAPH_REQUEST_ROOT")
    expected = reference(goal["expected"])
    require(graph.roots[goal["index"]] == expected, "MODEL_GRAPH_REQUEST_ROOT")
    selected = next(node for node in graph.nodes if node["digest"] == expected["digest"])
    formula(goal["claim"], budget)
    require(canonical(goal["claim"], budget.limits) ==
            canonical(selected["object"]["payload"]["conclusion"], budget.limits),
            "MODEL_GRAPH_REQUEST_CLAIM")
    return Program(graph, request_bytes, goal, selected)


def _base_outcome(program):
    return {
        "status": "OPEN",
        "resolution": "NATIVE_REPLAY_REQUIRED",
        "kernel_checked": False,
        "host_structure_checked": True,
        "source_sha256": program.source_digest,
        "request_sha256": program.request_digest,
        "claim": program.request["claim"],
        "root": program.request["expected"],
        "nodes_inventoried": len(program.inventory.nodes),
        "dependencies": [program.inventory.reference(node) for node in program.inventory.nodes],
        "source_to_parameter_binding": "HOST_STRUCTURE_ONLY_NATIVE_REPLAY_REQUIRED",
        "production_admitted": False,
        "physical_qualification_established": False,
    }


def _base_inventory(document):
    """Read the object roster in the same layer order as the owned native harness."""
    base = document["base"]
    if base is None:
        return 0, []

    code = "MODEL_GRAPH_NATIVE_INVENTORY"
    statistical = fields(base["program"], ["assumptions", "base", "format", "nodes", "roots"], code)
    require(statistical["format"] == "scicert-proof-program/0.4" and
            type(statistical["assumptions"]) is list and type(statistical["nodes"]) is list, code)
    entries = statistical["assumptions"] + statistical["nodes"]
    if statistical["base"] is not None:
        common_base = fields(statistical["base"], ["program", "request"], code)
        common = fields(common_base["program"], ["assumptions", "format", "legacy", "nodes", "roots"], code)
        require(common["format"] == "scicert-proof-program/0.3" and
                type(common["assumptions"]) is list and type(common["nodes"]) is list, code)
        entries.extend(common["assumptions"])
        entries.extend(common["nodes"])
        if common["legacy"] is not None:
            legacy = common["legacy"]
            require(type(legacy) is dict and type(legacy.get("objects")) is list, code)
            entries.extend(legacy["objects"])
    return len(statistical["nodes"]), entries


def _confirmed_native(program, response, budget):
    expected_fields = {
        "accepted", "scope", "selected", "claim", "assumptions", "checked_nodes",
        "base_nodes", "base_objects", "requests", "production_admitted",
    }
    if type(response) is dict and response == {"accepted": False}:
        require(False, "MODEL_GRAPH_REJECTED", "The native model-graph certifier rejected this source/request pair")
    fields(response, sorted(expected_fields), "MODEL_GRAPH_NATIVE_RESPONSE")
    require(response["accepted"] is True and response["production_admitted"] is False and
            response["scope"] == "EXPERIMENTAL_MODEL_GRAPH_CONDITIONAL_HASH_PENDING",
            "MODEL_GRAPH_NATIVE_AUTHORITY")
    require(response["selected"] == program.request["expected"],
            "MODEL_GRAPH_SELECTED_ROOT")
    require(response["claim"] == canonical(program.request["claim"], budget.limits).decode("ascii"),
            "MODEL_GRAPH_SELECTED_CLAIM")
    base_nodes, base_entries = _base_inventory(program.inventory.document)
    require(type(response["checked_nodes"]) is int and response["checked_nodes"] == len(program.inventory.nodes) and
            type(response["base_nodes"]) is int and response["base_nodes"] == base_nodes and
            type(response["base_objects"]) is int and response["base_objects"] == len(base_entries) and
            type(response["assumptions"]) is list,
            "MODEL_GRAPH_NATIVE_INVENTORY")
    expected = {}
    for entry in (*program.inventory.nodes, *base_entries):
        budget.tick()
        fields(entry, ["digest", "object"], "MODEL_GRAPH_HASH_INVENTORY")
        key = identity(entry["digest"])
        require(key not in expected, "MODEL_GRAPH_DUPLICATE_HASH_REQUEST")
        expected[key] = DOMAIN + canonical(entry["object"], budget.limits)

    requests = response["requests"]
    require(type(requests) is list, "MODEL_GRAPH_HASH_REQUESTS")
    declared = set()
    confirmed = []
    for item in requests:
        budget.tick()
        fields(item, ["declared", "preimage"], "MODEL_GRAPH_HASH_REQUEST")
        key = identity(item["declared"])
        require(key not in declared, "MODEL_GRAPH_DUPLICATE_HASH_REQUEST")
        require(key in expected, "MODEL_GRAPH_HASH_INVENTORY")
        require(type(item["preimage"]) is str, "MODEL_GRAPH_HASH_PREIMAGE")
        try:
            preimage = item["preimage"].encode("ascii")
        except UnicodeEncodeError as error:
            raise VerificationError("MODEL_GRAPH_HASH_PREIMAGE") from error
        actual = raw_digest(preimage)
        require(preimage == expected[key] and actual == key, "MODEL_GRAPH_HASH_PREIMAGE")
        declared.add(key)
        confirmed.append({"declared": key, "preimage_sha256": actual})
    require(declared == expected.keys(), "MODEL_GRAPH_HASH_INVENTORY")
    return {
        "status": "CONDITIONAL_PROOF_GRAPH_CHECKED",
        "resolution": "NATIVE_SOURCE_CONFIRMED",
        "kernel_checked": True,
        "host_structure_checked": True,
        "source_sha256": program.source_digest,
        "request_sha256": program.request_digest,
        "claim": program.request["claim"],
        "root": program.request["expected"],
        "nodes_checked": response["checked_nodes"],
        "base_nodes": response["base_nodes"],
        "base_objects": response["base_objects"],
        "assumptions": response["assumptions"],
        "dependencies": [program.inventory.reference(node) for node in program.inventory.nodes],
        "hash_preimages_confirmed": True,
        "hash_requests": confirmed,
        "scope": "EXPERIMENTAL_MODEL_GRAPH_SOURCE_CONFIRMED",
        "source_to_parameter_binding": "KERNEL_ORIGINAL_BYTE_DECODING",
        "content_identity_verification_in_host_tcb": True,
        "production_admitted": False,
        "physical_qualification_established": False,
    }


def _native_cohort_files(profile, package):
    """Resolve the source and data files selected by the model replay."""
    manifest_path = package / NATIVE_COHORT_MANIFEST.relative_to(PACKAGE)
    manifest = json.loads(manifest_path.read_text())
    require(type(manifest) is dict and
            manifest.get("format") == "scicert-model-graph-native-cohort/0.1" and
            manifest.get("module_count") == NATIVE_MODULES and
            manifest.get("model_profile_audits") == NATIVE_AUDITS and
            type(manifest.get("groups")) is list,
            "MODEL_GRAPH_PROFILE_INTEGRITY")
    packaged = profile.is_relative_to(package)
    root = package if packaged else profile.parents[2]
    bridge = profile.parent
    proof_root = package / "proofs" if packaged else root / "scicert/proofs"
    cohort = []
    for group in manifest["groups"]:
        require(type(group) is dict and set(group) == {"root", "path", "modules"} and
                group["root"] in {"bridge", "proofs"} and
                type(group["path"]) is str and type(group["modules"]) is list and
                all(type(name) is str and name for name in group["modules"]),
                "MODEL_GRAPH_PROFILE_INTEGRITY")
        relative = Path(group["path"])
        require(not relative.is_absolute() and ".." not in relative.parts,
                "MODEL_GRAPH_PROFILE_INTEGRITY")
        folder = (bridge if group["root"] == "bridge" else proof_root) / relative
        cohort.append((folder, list(group["modules"])))
    entries = [(folder, name) for folder, names in cohort for name in names]
    require(len(entries) == NATIVE_MODULES and cohort[-1] ==
            (profile, manifest["groups"][-1]["modules"]),
            "MODEL_GRAPH_PROFILE_INTEGRITY")
    for folder, name in entries:
        source = folder / (name + ".lean")
        require(source.is_file() and not source.is_symlink() and
                source.resolve().is_relative_to(root),
                "MODEL_GRAPH_PROFILE_INTEGRITY", str(source))

    source_alias = package / "spec" / manifest["source_alias"]
    fixtures = [package / "spec" / name for name in manifest["fixtures"]]
    paths = [folder / (name + ".lean") for folder, name in entries]
    paths += [manifest_path, source_alias, *fixtures]

    return root, cohort, manifest, paths, source_alias


def packaged_model_graph_sources(package):
    """Return distribution-relative paths for the ordinary installed source cohort."""
    package = Path(package).resolve()
    profile = package / DEFAULT_MODEL_GRAPH_PROFILE.relative_to(PACKAGE)
    _, _, _, paths, _ = _native_cohort_files(profile, package)
    return tuple(path.relative_to(package.parent).as_posix() for path in paths)


class ModelGraphBackend:
    """Host-selected Lean installation plus the owned model-mean source cohort."""

    def __init__(self, installation, profile=None, *, replay_cache=None):
        require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
        self.installation = installation
        selected = DEFAULT_MODEL_GRAPH_PROFILE if profile is None else Path(profile)
        self.profile = selected.resolve()
        require(self.profile.is_dir() and not selected.is_symlink(),
                "MODEL_GRAPH_PROFILE_INTEGRITY")
        self.harness = self.profile / "ModelGraphRuntimeHarness.lean"
        require(self.harness.is_file() and not self.harness.is_symlink(),
                "MODEL_GRAPH_PROFILE_INTEGRITY")
        self.replay_cache = None if replay_cache is None else Path(replay_cache).resolve()
        self._prepared = None

    def _cohort(self):
        """Resolve the complete owned cohort without importing research helpers."""
        root, cohort, manifest, paths, source_alias = _native_cohort_files(self.profile, PACKAGE)
        bridge = self.profile.parent

        def sources():
            return {path.relative_to(root).as_posix(): raw_digest(path.read_bytes())
                    for path in paths}

        def verify_source_alias(environment_root):
            pin = json.loads(source_alias.read_text())
            owned = bridge / manifest["alias_profile"] / (manifest["alias_module"] + ".lean")
            approved = Path(environment_root) / pin["approved_environment_path"]
            return (pin["commit"] == "f897ebcf72cd16f89ab4577d0c826cd14afaafc7" and
                    pin["source_sha256"] == raw_digest(owned.read_bytes()) ==
                    raw_digest(approved.read_bytes()))

        return root, _BoundedLeanReplay, cohort, sources, verify_source_alias

    @staticmethod
    def _remaining(budget, installation, cap=None):
        budget.tick()
        seconds = installation.remaining_timeout(budget)
        return seconds if seconds is None or cap is None else min(seconds, cap)

    def _prepare(self, budget):
        _, replay_type, cohort, sources, verify_source_alias = self._cohort()
        before = sources()
        helper = raw_digest(Path(__file__).read_bytes())
        checker, registry = build_identity(), registry_identity()
        if self._prepared is not None:
            require(self._prepared["source_hashes"] == before and
                    self._prepared["helper_sha256"] == helper and
                    self._prepared["checker_build"] == checker and
                    self._prepared["registry"] == registry,
                    "MODEL_GRAPH_SOURCE_CHANGED")
            return self._prepared
        require(verify_source_alias(self.installation.proof_environment.root),
                "MODEL_GRAPH_SOURCE_ALIAS")
        replay = replay_type(self.installation, self.replay_cache,
                             self.installation.proof_environment.identity)
        entries = [(folder, name) for folder, names in cohort for name in names]
        by_name = {name: (folder, name) for folder, name in entries}
        require(len(by_name) == len(entries), "MODEL_GRAPH_MODULE_IDENTITY")
        by_import = {name.replace("/", "."): name for _, name in entries}
        imports = {
            name: [by_import[item] for item in re.findall(
                r"^import\s+(\S+)", (folder / (name + ".lean")).read_text(), re.M)
                if item in by_import]
            for folder, name in entries
        }
        dependents = {name: [] for _, name in entries}
        for name, dependencies in imports.items():
            for dependency in dependencies:
                dependents[dependency].append(name)
        priority = {}

        def remaining_path(name, active=frozenset()):
            if name not in priority:
                require(name not in active, "MODEL_GRAPH_IMPORT_CYCLE")
                folder, _ = by_name[name]
                weight = (folder / (name + ".lean")).stat().st_size / 1024
                priority[name] = weight + max(
                    (remaining_path(child, active | {name}) for child in dependents[name]),
                    default=0)
            return priority[name]

        for _, name in entries:
            remaining_path(name)
        records = {}
        pending = set(by_name)
        running = {}
        workers = min(8, os.cpu_count() or 1, len(entries))
        # Compile independent modules concurrently, prioritizing long import chains.
        # Every module and axiom audit is retained; no input verdict is cached.
        with ThreadPoolExecutor(max_workers=workers) as pool:
            def schedule():
                ready = sorted((name for name in pending
                                if all(item in records for item in imports[name])),
                               key=lambda name: (priority[name], name), reverse=True)
                for name in ready[:workers - len(running)]:
                    folder, _ = by_name[name]
                    pending.remove(name)
                    future = pool.submit(
                        replay.compile, folder, name,
                        self._remaining(budget, self.installation))
                    running[future] = name

            schedule()
            while running:
                done, _ = wait(running, return_when=FIRST_COMPLETED)
                for future in done:
                    name = running.pop(future)
                    result = future.result()
                    records[name] = result
                    if result["outcome"] == "TIME_LIMIT":
                        raise VerificationError(
                            "TIME_LIMIT", "Model-graph library compilation exceeded budget")
                    require(result["outcome"] == "ACCEPTED", "MODEL_GRAPH_KERNEL_REJECTED",
                            name + ": " + result.get("diagnostics", ""))
                schedule()
        require(not pending, "MODEL_GRAPH_IMPORT_CYCLE")
        replay.hits = sum(bool(row.get("replay_cache_hit")) for row in records.values())
        replay.misses = len(records) - replay.hits
        audits = {}
        for folder, name in entries:
            result = records[name]
            if folder == self.profile:
                source = folder / (name + ".lean")
                for theorem in re.findall(r"#print axioms ([\w.]+)", source.read_text()):
                    found = re.search(
                        r"'SciCert\.Scientific\.(?:ModelMeanSource|ModelGraph)\." +
                        re.escape(theorem) +
                        r"' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)",
                        result.get("diagnostics", ""), re.S)
                    audits[name + ":" + theorem] = bool(found)
        require(len(records) == NATIVE_MODULES and len(audits) == NATIVE_AUDITS and
                all(audits.values()), "MODEL_GRAPH_INCOMPLETE_KERNEL_AUDIT")
        require(before == sources() and helper == raw_digest(Path(__file__).read_bytes()) and
                checker == build_identity() and registry == registry_identity(),
                "MODEL_GRAPH_SOURCE_CHANGED")
        self._prepared = {
            "format": "scicert-model-graph-native-library/0.1",
            "source_hashes": before,
            "helper_sha256": helper,
            "checker_build": checker,
            "registry": registry,
            "package_origin": str(Path(__file__).resolve()),
            "method_compilations": [records[name] for _, name in entries],
            "method_audits": audits,
            "replay_cache": replay.receipt(),
            "proof_environment": self.installation.proof_environment.receipt(),
            "compiled_imports_in_tcb": True,
            "input_proof_reused": False,
        }
        return self._prepared

    def replay(self, packet, request, approval, budget):
        """Decode and certify one exact packet/request/approval byte triple."""
        try:
            with self.installation.session(budget):
                root, _, _, sources, _ = self._cohort()
                before = sources()
                evidence = copy.deepcopy(self._prepare(budget))
                wire = packet.hex() + "\t" + request.hex() + "\t" + approval.hex() + "\n"
                try:
                    run = subprocess.run(
                        self.installation.proof_command("--run", str(self.harness)),
                        cwd=self.profile, env=self.installation.environment(),
                        capture_output=True, text=True, input=wire,
                        timeout=self._remaining(budget, self.installation, 180))
                except subprocess.TimeoutExpired as error:
                    raise VerificationError("TIME_LIMIT", "Model-graph runtime exceeded budget") from error
                lines = run.stdout.splitlines()
                require(run.returncode == 0 and run.stderr == "" and len(lines) == 1,
                        "MODEL_GRAPH_RUNTIME", run.stderr[-4000:])
                # Native hash preimages are transport strings and include the
                # core domain-separator NUL. Source/request JSON still uses the
                # strict semantic decoder above; only this owned response gets
                # a bounded transport parse, followed by exact field checks.
                require(len(lines[0]) <= budget.limits.bytes, "BYTE_LIMIT")
                def unique(pairs):
                    value = {}
                    for key, item in pairs:
                        require(key not in value, "DUPLICATE_KEY", key)
                        value[key] = item
                    return value
                def invalid_number(_):
                    require(False, "MODEL_GRAPH_NATIVE_NUMBER")
                try:
                    response = json.loads(lines[0], object_pairs_hook=unique,
                                          parse_float=invalid_number,
                                          parse_constant=invalid_number)
                except (ValueError, UnicodeError) as error:
                    raise VerificationError("MODEL_GRAPH_NATIVE_RESPONSE") from error
                require(before == sources() and
                        evidence["helper_sha256"] == raw_digest(Path(__file__).read_bytes()),
                        "MODEL_GRAPH_SOURCE_CHANGED")
                evidence.update(
                    runtime={"exit_code": run.returncode, "lines": 1, "framing_exact": True},
                    sources_unchanged=True,
                    profile_root=str(self.profile),
                    repository_root=str(root),
                    proof_environment=self.installation.proof_environment.receipt(),
                )
                return response, evidence
        except BaseException:
            self._prepared = None
            raise


def verify(packet, request, *, approval=None, proof_backend=None, budget=None):
    budget = budget or Budget()
    program = elaborate(packet, request, budget)
    approval = canonical(None, budget.limits) if approval is None else (
        approval if type(approval) is bytes else canonical(approval, budget.limits))
    ingress(approval, budget.limits)
    if proof_backend is None:
        return _base_outcome(program)
    require(isinstance(proof_backend, ModelGraphBackend),
            "UNSUPPORTED_MODEL_GRAPH_BACKEND",
            "Select an owned model-graph source profile explicitly")
    response, evidence = proof_backend.replay(
        program.inventory.packet, program.request_bytes, approval, budget)
    outcome = _confirmed_native(program, response, budget)
    outcome.update(
        approval_sha256=raw_digest(approval),
        kernel_evidence=evidence,
        native_scope=response["scope"],
    )
    return outcome


def inspection(packet, budget=None):
    graph = inventory(packet, budget)
    return {
        "format": "scicert-inspection/0.2",
        "objects": len(graph.nodes),
        "kinds": {"certificate": len(graph.nodes)},
        "roots": list(graph.roots),
        "mathematically_verified": False,
        "native_review_required": True,
        "source_sha256": raw_digest(graph.packet),
    }
