"""Optional owned-Lean validation for bounded source-supplied module graphs.

This module never changes :func:`scicert.language.v1.modules.resolve` or the
compiler.  Every call reparses and resolves the original supplied bytes and
reconstructs the complete lock before rendering a fresh input proof.  Lean
checks finite graph/order/namespace/symbol/lock predicates.  SHA-256 and module
identity hashes remain host-computed premises.  Filesystem admission is only an
explicit host label, never a native proof of paths, search roots, or authority.
No semantic-preservation, Python-equivalence, scientific-qualification, or W40
completion claim is made.
"""
from __future__ import annotations

import json
from pathlib import Path
import tempfile

from ...core.budget import Budget, Limits
from ...core.errors import require
from ...core.lean_bridge import LeanInstallation
from ...core.owned_kernel import check_owned_source
from . import ast as module_ast
from . import modules as module_resolver
from . import parser as module_parser
from .modules import _all_names, digest, has_selective_imports, resolve, validate_resolution


NATIVE_PROFILE = "scicert-v1-bounded-source-module-graph-native/1"
REPORT_FORMAT = "scicert-v1-module-native-report/1"
LOCK_FORMAT = "scicert-v1-local-module-lock/1"
FILESYSTEM_NOT_ESTABLISHED = "not-established"
FILESYSTEM_HOST_ADMITTED = "explicit-search-roots-admitted-by-host"
FILESYSTEM_ADMISSIONS = frozenset({FILESYSTEM_NOT_ESTABLISHED, FILESYSTEM_HOST_ADMITTED})

NATIVE_MODULES = [
    "SciCert.Units",
    "SciCert.Scientific.Measures",
    "SciCert.Language.Types",
    "SciCert.Language.V1.ModulesNative",
]
_METHOD_PREFIX = "SciCert.Language.V1.ModulesNative."
METHOD_AUDITS = [_METHOD_PREFIX + name for name in [
    "native_contract",
    "cycle_rejected",
    "ambiguous_namespace_rejected",
    "stale_order_rejected",
    "tampered_digest_rejected",
    "unknown_export_rejected",
    "namespace_resolution_deterministic",
]]
INPUT_NAMESPACE = "SciCert.Language.V1.ModuleGraphInput"
INPUT_VALID = INPUT_NAMESPACE + ".native_valid"
INPUT_REJECTED = INPUT_NAMESPACE + ".native_rejected"
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
MAX_NATIVE_SOURCE_BYTES = 100_000


def _premises(sha256_host_bound, filesystem_admission):
    require(sha256_host_bound is True, "HOST_SHA256_PREMISE_REQUIRED",
            "The host must explicitly bind source and module SHA-256 identities")
    require(type(filesystem_admission) is str and filesystem_admission in FILESYSTEM_ADMISSIONS,
            "UNSUPPORTED_PATH_AUTHORITY",
            "Filesystem admission must be an explicit supported host premise, not a path")
    return {
        "sha256HostBound": True,
        "filesystemAdmission": (
            "explicitSearchRootsAdmittedByHost"
            if filesystem_admission == FILESYSTEM_HOST_ADMITTED else "notEstablished"
        ),
    }


def _prepare(source, dependencies, artifact, sha256_host_bound, filesystem_admission):
    host = _premises(sha256_host_bound, filesystem_admission)
    # Materialize once: replay and the naming-order packet must see identical bytes.
    if isinstance(dependencies, (bytes, str)):
        # Preserve the byte-only resolver's public type diagnostic.
        resolve(source, dependencies)
    dependencies = tuple(dependencies)
    resolution = resolve(source, dependencies)
    lock = resolution.lock if artifact is None else validate_resolution(resolution, artifact)
    parsed = [module_parser.parse(source)] + [module_parser.parse(raw) for raw in dependencies]
    identities = {(row.name, row.version): row for row in resolution.dependency_order}
    ordered = {(row["name"], row["version"]): index for index, row in enumerate(lock["modules"])}
    require(len(ordered) == len(lock["modules"]) == len(identities), "MODULE_NATIVE_GRAPH")

    nodes = []
    for row in lock["modules"]:
        key = row["name"], row["version"]
        identity = identities[key]
        imports = []
        for edge in row["imports"]:
            target = edge["name"], edge["version"]
            require(target in ordered, "MODULE_NATIVE_GRAPH")
            imports.append({**edge, "target": ordered[target]})
        symbols = [symbol for symbol in lock["symbols"]
                   if (symbol["module"], symbol["version"], symbol["source_sha256"]) ==
                   (row["name"], row["version"], row["source_sha256"])]
        nodes.append({
            "name": row["name"],
            "version": row["version"],
            "language": identity.language,
            "sourceSha256": row["source_sha256"],
            "moduleSha256": identity.module_sha256,
            "sourceBytes": row["source_bytes"],
            "imports": imports,
            "symbols": symbols,
        })

    occupied = set()
    for module in parsed:
        occupied.update(_all_names(module.declarations))
    packet = {
        "lockFormat": lock["format"],
        "rootName": lock["root"]["name"],
        "rootVersion": lock["root"]["version"],
        "rootSourceSha256": lock["root"]["source_sha256"],
        "linkedAstSha256": lock["linked_ast_sha256"],
        "semanticPreservationProved": lock["semantic_preservation_proved"],
        "scientificQualificationEstablished": lock["scientific_qualification_established"],
        "host": host,
        "initialOccupied": sorted(occupied),
        "namingOrder": [ordered[(module.name, module.version)] for module in parsed],
        "nodes": nodes,
    }
    if has_selective_imports(lock):
        from . import compiler_modules as modules
        compiled = modules.native.compile_source(source, dependencies, expected_lock=lock)
        files, exports, _, globals_ir, _ = modules.source_packet(source, dependencies, lock, compiled)
        originals = {m.source_sha256: list(m.source) for m in parsed}
        packet["selection"] = {
            "files": files,
            "originals": [originals[node["sourceSha256"]] for node in nodes],
            "types": [(d["name"], d["y"]) for d in globals_ir],
        }
    return packet, lock


def _string(value):
    return json.dumps(value, ensure_ascii=False)


def _list(values):
    return "[" + ", ".join(values) + "]"


def _lean_import(edge):
    return (
        "{importNamespace := " + _string(edge["namespace"]) +
        ", targetName := " + _string(edge["name"]) +
        ", targetVersion := " + _string(edge["version"]) +
        ", targetSourceSha256 := " + _string(edge["source_sha256"]) +
        ", target := " + str(edge["target"]) +
        (", selected := some " + _list([_string(n) for n in edge["only"]]) if "only" in edge else "") + "}"
    )


def _lean_symbol(symbol):
    span = symbol["span"]
    fields = [
        ("moduleName", _string(symbol["module"])),
        ("version", _string(symbol["version"])),
        ("sourceSha256", _string(symbol["source_sha256"])),
        ("originalName", _string(symbol["original_name"])),
        ("linkedName", _string(symbol["linked_name"])),
        ("kind", _string(symbol["kind"])),
        ("start", str(span["start"])),
        ("finish", str(span["end"])),
        ("line", str(span["line"])),
        ("column", str(span["column"])),
    ]
    return "{" + ", ".join(name + " := " + value for name, value in fields) + "}"


def _lean_node(node):
    fields = [
        ("name", _string(node["name"])),
        ("version", _string(node["version"])),
        ("language", _string(node["language"])),
        ("sourceSha256", _string(node["sourceSha256"])),
        ("moduleSha256", _string(node["moduleSha256"])),
        ("sourceBytes", str(node["sourceBytes"])),
        ("imports", _list([_lean_import(edge) for edge in node["imports"]])),
        ("symbols", _list([_lean_symbol(symbol) for symbol in node["symbols"]])),
    ]
    return "{" + ", ".join(name + " := " + value for name, value in fields) + "}"


def _lean_packet(packet):
    host = packet["host"]
    fields = [
        ("lockFormat", _string(packet["lockFormat"])),
        ("rootName", _string(packet["rootName"])),
        ("rootVersion", _string(packet["rootVersion"])),
        ("rootSourceSha256", _string(packet["rootSourceSha256"])),
        ("linkedAstSha256", _string(packet["linkedAstSha256"])),
        ("semanticPreservationProved", str(packet["semanticPreservationProved"]).lower()),
        ("scientificQualificationEstablished", str(packet["scientificQualificationEstablished"]).lower()),
        ("host", "{sha256HostBound := " + str(host["sha256HostBound"]).lower() +
         ", filesystemAdmission := ." + host["filesystemAdmission"] + "}"),
        ("initialOccupied", _list([_string(name) for name in packet["initialOccupied"]])),
        ("namingOrder", _list([str(index) for index in packet["namingOrder"]])),
        ("nodes", _list([_lean_node(node) for node in packet["nodes"]])),
    ]
    return "{" + ",\n    ".join(name + " := " + value for name, value in fields) + "}"


SELECTION_MODULE = "SciCert.Language.V1.ModuleSelection"


def _render_selection(packet, theorem, truth):
    from . import compiler_modules as modules
    witness = packet["selection"]
    files = _list([modules.file_term(f) for f in witness["files"]])
    types = _list(["(" + str(list(modules.native._name_bytes(name))) + "," + modules.arrays.ty(ty) + ")"
                   for name, ty in witness["types"]])
    return f"""import {SELECTION_MODULE}

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

namespace {INPUT_NAMESPACE}
open SciCert.Language.V1
open SciCert.Language.V1.ModulesNative

def packet : Packet :=
  {_lean_packet(packet)}
def files : List CompilerModules.File := {files}
def originals : List (List UInt8) := {witness["originals"]}
def globalTypes : List (List UInt8 × CompilerModules.Ty) := {types}

theorem {theorem} : ModuleSelection.valid packet files originals globalTypes = {truth} := by
  decide +kernel

#print axioms {theorem}
end {INPUT_NAMESPACE}
"""


def _render_packet(packet, *, accepted=True):
    theorem = "native_valid" if accepted else "native_rejected"
    truth = "true" if accepted else "false"
    if "selection" in packet:
        return _render_selection(packet, theorem, truth)
    return f"""import SciCert.Language.V1.ModulesNative

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace {INPUT_NAMESPACE}
open SciCert.Language.V1.ModulesNative

def packet : Packet :=
  {_lean_packet(packet)}

theorem {theorem} : Valid packet = {truth} := by
  decide +kernel

#print axioms {theorem}
end {INPUT_NAMESPACE}
"""


def render_native_proof(source, dependencies=(), *, artifact=None, sha256_host_bound,
                        filesystem_admission=FILESYSTEM_NOT_ESTABLISHED):
    """Render a fresh owned Lean proof from exact source bytes and a valid lock."""
    packet, _ = _prepare(source, dependencies, artifact,
                         sha256_host_bound, filesystem_admission)
    generated = _render_packet(packet)
    require(len(generated.encode("utf-8")) <= MAX_NATIVE_SOURCE_BYTES,
            "MODULE_NATIVE_SOURCE_LIMIT")
    return generated


def _assert_axiom_policy(evidence):
    for cohort in (evidence["method_audits"], evidence["input_audits"]):
        for row in cohort.values():
            require(row["passed"] is True and set(row["axioms"]) <= ALLOWED_AXIOMS and
                    "sorryAx" not in row["axioms"], "MODULE_NATIVE_AXIOM_POLICY")


def _check_packet(installation, packet, proof_source, budget, *, accepted=True):
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    generated = _render_packet(packet, accepted=accepted)
    require(len(generated.encode("utf-8")) <= MAX_NATIVE_SOURCE_BYTES,
            "MODULE_NATIVE_SOURCE_LIMIT")
    owned, audits = NATIVE_MODULES, METHOD_AUDITS
    helpers = [Path(module.__file__) for module in (module_resolver, module_parser, module_ast)]
    if "selection" in packet:
        from . import compiler_modules as modules
        deps, methods = modules.requirements()
        owned = list(dict.fromkeys([*owned, *deps, SELECTION_MODULE]))
        audits = list(dict.fromkeys([*audits, *methods, SELECTION_MODULE + ".no_projection_without_selections"]))
        helpers.extend(modules.helpers())
    evidence = check_owned_source(
        installation, owned, audits, [INPUT_VALID if accepted else INPUT_REJECTED],
        generated, proof_source, budget, helpers=[Path(__file__), *helpers],
    )
    _assert_axiom_policy(evidence)
    return evidence


def validate_native(source, dependencies=(), *, installation, artifact=None, sha256_host_bound,
                    filesystem_admission=FILESYSTEM_NOT_ESTABLISHED, proof_source=None, budget=None):
    """Replay original bytes and validate their bounded graph with owned Lean.

    ``proof_source`` is only a fresh output location for the generated proof; it
    is never a module search path or an authority input.  A stored native report
    cannot be substituted for this fresh source-and-artifact replay.
    """
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget(Limits(seconds=280))
    packet, lock = _prepare(source, dependencies, artifact,
                            sha256_host_bound, filesystem_admission)
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix="scicert-v1-module-native-") as folder:
            evidence = _check_packet(installation, packet, Path(folder) / "ModuleGraph.lean", budget)
    else:
        evidence = _check_packet(installation, packet, proof_source, budget)
    return {
        "format": REPORT_FORMAT,
        "profile": NATIVE_PROFILE,
        "accepted": True,
        "kernel_checked": True,
        "per_input_kernel_proof": True,
        "input_proof_reused": False,
        "module_count": len(packet["nodes"]),
        "import_count": sum(len(node["imports"]) for node in packet["nodes"]),
        "symbol_count": sum(len(node["symbols"]) for node in packet["nodes"]),
        "lock_sha256": digest(lock),
        "host_premises": {
            "sha256": "host-recomputed-from-exact-source-bytes-and-canonical-module-identities",
            "filesystem_admission": filesystem_admission,
        },
        "native_scope": {
            "bounded_graph_and_lock_correspondence": True,
            "exact_dependency_first_dfs": True,
            "original_selective_closure_checked": "selection" in packet,
            "namespace_export_and_linked_name_tables": True,
            "sha256_computed_by_lean": False,
            "filesystem_verified": False,
            "python_equivalence_proved": False,
            "ast_transformation_proved": False,
            "semantic_preservation_proved": False,
            "scientific_qualification_established": False,
            "w40_complete": False,
        },
        "kernel": evidence,
    }


__all__ = [
    "ALLOWED_AXIOMS", "FILESYSTEM_HOST_ADMITTED", "FILESYSTEM_NOT_ESTABLISHED",
    "INPUT_NAMESPACE", "METHOD_AUDITS", "NATIVE_MODULES", "NATIVE_PROFILE",
    "REPORT_FORMAT", "render_native_proof", "validate_native",
]
