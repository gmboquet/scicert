"""Source of public discovery views. Describes routes, never a scientific verdict."""
from __future__ import annotations

from dataclasses import asdict
import hashlib
import json

from .ast import LanguageError


FORMAT = "scicert-language-registry/1"
EDITOR = "scicert-language-editor/1"
AXES = ("parse", "type", "lower", "execute", "bound", "replay", "proof")
STUDY_COMMANDS = ("predict-study", "check-study", "replay-study")
WORKFLOW_COMMANDS = ("compile", "run-compiled", "workflow", "replay-workflow", "inspect", "explain")
PROOF_COMMANDS = ("prove-compilation", "replay-compilation-proof")
WORKFLOW_PROFILES = ("exact-computation/1", "owned-scientific-denotations/v1",
                     "scalar-linear-bounded-mean/v1", "symbolic-questions/1", "scientific-rsi/1")
SCOPE = ("These entries describe implemented interfaces. A source must still pass admission. "
         "No result, kernel proof, field performance or recursive improvement follows from discovery.")


def workflow_profile(module):
    """Preserve the published envelope even when a question carries a typed investigation."""
    from .scientific_study_graph import selected_study

    kinds = {d["category"] for d in module.declarations if d.kind == "scientific"}
    if selected_study(module) is not None:
        return WORKFLOW_PROFILES[4]
    if not kinds:
        return WORKFLOW_PROFILES[0]
    if "question" in kinds:
        return WORKFLOW_PROFILES[3]
    if "claim" in kinds:
        return WORKFLOW_PROFILES[2]
    return WORKFLOW_PROFILES[1]


def diagnostic_hint(code, command):
    """Only suggest a route for a known diagnostic from this command."""
    if command != "study" or code not in {
        "STUDY_PHASE", "STUDY_PROFILE", "STUDY_PROOF_SCOPE", "STUDY_CONTRACT",
        "INVESTIGATION_EFFECT", "STUDY_PROPOSAL_SCOPE", "STUDY_REPLAY_MISMATCH",
    }:
        return None
    from .studies.profile_registry import study_profiles

    return {"registry": FORMAT, "command": "scicert-language capabilities --command study --manual",
            "profiles": sorted([*study_profiles(), "exact-computation/1"]),
            "next": "Check the assurance declaration, selected phase and required originals before opening data."}


def _workflow():
    from .compiler import CEILINGS
    from .runtime import Limits

    def row(summary, typed, lowered, execution, bounds, replay, proof, *,
            options, defaults, exclusions, evidence, combinations=()):
        return dict(family="workflow", summary=summary, parse="SciCert 1.0 module", type=typed,
                    lower=lowered, execute=execution, bound=bounds, replay=replay, proof=proof,
                    options=options, defaults=defaults, exclusions=exclusions, evidence=evidence,
                    combinations=list(combinations))

    return {
        "exact-computation/1": row(
            "Evaluate a finite calculation on exact inputs.",
            "Exact finite values, nominal types, dimensions and declared effects.",
            "Checked pure code and typed source IR with the resolved module lock.",
            "Reference evaluator. Parallel collections use the serial reference scheduler.",
            "Per-run ceilings " + _json(CEILINGS) + ". These are resource limits.",
            "Replay the original source, module closure, input map, binding and trace.",
            "Only the applicable compiler fragment can be submitted to the selected kernel.",
            options=["dependency", "inputs", "binding", "original", "develop", "selected",
                     "freeze_only", "proposal_menu", "propose", "proposal_dependency",
                     "write_candidate", "issue_only", "plan", "parent", *asdict(Limits())],
            defaults={"binding": "result", **asdict(Limits())},
            exclusions=["Non-exact input values", "Unbound foreign effects", "General convergence claims"],
            evidence=["Original source and selected modules", "Exact values and execution receipt"],
            combinations=[dict(conditions="run-compiled", scope="Requires the matching compiled artifact.",
                               exclusions=["A changed input declaration invalidates the artifact."]),
                          dict(conditions="replay", scope="Reuse recorded bounds and binding.",
                               exclusions=["No replacement execution request."]),
                          dict(conditions="study --issue-only --original", scope="Issue a typed data-only forecast.",
                               exclusions=["No simultaneous assessment, development history or study assets."]),
                          dict(conditions="study --develop", scope="Use the authored bounded development policy.",
                               exclusions=["No data-only input map, proof backend, prior receipt or field journal."]),
                          dict(conditions="study --proposal-menu or --propose", scope="Inspect the admitted decision switch.",
                               exclusions=["No data, execution or assessment controls."])]),
        "owned-scientific-denotations/v1": row(
            "Bind scientific declarations and evaluate the admitted checks.",
            "Per-constructor signatures, physical dimensions and declared supports.",
            "Source-bound scientific denotations and a separate checked calculation.",
            "Execute the selected calculation and dispatch only declared verifier routes.",
            "Constructor-specific premises and uncertainty support.",
            "Rebuild admission and repeat the request with the same originals.",
            "Only obligations with a supported proof route and all premises supplied.",
            options=["dependency", "binding", "inputs", "module_lock", "module_lock_sha256"], defaults={},
            exclusions=["General physical validity", "A request with no matching evidence consumer"],
            evidence=["Independent target and original attachments", "Each claim's applicable verifier"]),
        "scalar-linear-bounded-mean/v1": row(
            "Check a scalar linear claim paired with a bounded-mean claim.",
            "One admitted claim pair and a compatible statistical center.",
            "Source-bound candidate proof graph.",
            "Compute the center and check the independently selected request.",
            "Declared support, sampling assumptions and exact bounds.",
            "Reconstruct source, independent request and certificate under the same backend.",
            "A selected backend checks the admitted obligations only.",
            options=["request", "backend", "artifact"], defaults={"backend": "exact-rational"},
            exclusions=["An independent request cannot be inferred from the producer."],
            evidence=["Adopted request", "Proof dependencies and kernel selection for strict Lean"]),
        "symbolic-questions/1": row(
            "State a question with alternatives, evidence obligations and an edit policy.",
            "Decision expressions and role-specific references.",
            "Question, comparison and procedure identities.",
            "Inspect obligations or execute an explicitly selected admitted helper.",
            "Declared budgets and feasibility obligations.",
            "Recheck the original closure and selected workflow inputs.", "unavailable",
            options=["dependency", "module_lock", "module_lock_sha256"], defaults={},
            exclusions=["No answer or empirical evidence is inferred from successful typing."],
            evidence=["An independent discriminator for unresolved alternatives"],
            combinations=[dict(conditions="investigation declaration", scope="Use the investigation study planner.",
                               exclusions=["No forecast execution through the question envelope."])]),
    }


def _native():
    from .compiler_native import native_profile_inventory

    needed = {
        "source": ["Original source bytes"],
        "inputs": ["Original source bytes", "Exact original inputs"],
        "request": ["Original source bytes", "Exact inputs and original request"],
        "modules": ["Original source bytes", "Selected original modules and lock", "Applicable input originals"],
    }
    profiles = {}
    for profile, selection in native_profile_inventory().items():
        profiles[profile] = dict(
            family="compiler-proof", summary="Check the admitted " + profile + " compiler fragment.",
            parse="Original fragment under the native source admission rules.",
            type="Fragment-specific types and closed input constraints.",
            lower="Independently reconstruct the source and IR terms for this fragment.",
            execute="Reference evaluation for the selected fragment.",
            bound="Native term and proof resource limits. No model discrepancy bound.",
            replay="Repeat admission and kernel checking with the original selection.",
            proof="Conditional on an accepted kernel result for this exact term and its premises.",
            options=["source", "output", "proof_source", "receipt", "lean",
                     *(["inputs"] if selection != "source" else []),
                     *(["dependency", "module_lock", "module_lock_sha256"] if selection == "modules" else [])], defaults={}, originals=selection,
            exclusions=["No automatic fallback to a different fragment.", "No general compiler theorem."],
            evidence=[*needed[selection], "Host-selected Lean installation"],
            combinations=[dict(conditions=selection, scope="Apply only the named fragment's original-input rules.",
                               exclusions=["A retained success cannot replace a proof run."])])
    return profiles


def _json(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":"), allow_nan=False)


def _identity(record):
    return "sha256:" + hashlib.sha256(_json(record).encode("utf-8")).hexdigest()


def study_help():
    """Keep the local parser's help independent of any parser construction."""
    from .studies.profile_registry import study_profiles

    return ("Study profiles\n  exact-computation/1  Inspect a calculation or issue a typed prediction.\n" + "\n".join(f"  {key}  {row['summary']}" for key, row in sorted(study_profiles().items()))
            + "\nUse capabilities --profile NAME --manual for conditions and evidence requirements.")


def _source_vocabulary():
    from .authoring import TEMPLATES
    from .error_terms import CAUSES
    from .error_budgets import REQUIRED
    from .investigation_forms import FORMS
    from .library_sources import STANDARD_SOURCES, _TEMPLATES
    from .parser import EFFECTS, KEYWORDS, SCIENTIFIC_KINDS
    from .scientific import EVIDENCE_CONSTRUCTORS
    from .scientific_components import FORMAT as COMPONENT, OPERATIONS, PROPERTIES
    from .scientific_method_selection import coverage
    from .studies.bindings import INTERFACES

    return {
        "keywords": sorted(KEYWORDS), "effects": sorted(EFFECTS),
        "declarations": sorted(SCIENTIFIC_KINDS | {"investigation"}),
        "contextual_declarations": ["component", "investigation"],
        "solver_coverage": coverage(),
        "error_budgets": {"causes": list(CAUSES), "required": list(REQUIRED), "established": False},
        "scientific_components": {"format": COMPONENT, "operations": sorted(OPERATIONS),
                                  "properties": sorted(PROPERTIES), "execution_authorized": False},
        "investigation_forms": {name: {**asdict(form), "obligations": list(form.obligations)}
                                for name, form in sorted(FORMS.items())},
        "templates": {name: data[2] for name, data in TEMPLATES.items()},
        "libraries": {name: {"version": "1", "file": ("templates/" if name in _TEMPLATES else "standard/") + file,
                              "source_sha256": pin}
                      for name, (file, pin) in {**_TEMPLATES, **STANDARD_SOURCES}.items()},
        "constructors": {name: list(args) for name, args in EVIDENCE_CONSTRUCTORS.items()},
        "registered_interfaces": {name: signature for signature, name in INTERFACES.items()},
    }


def _profiles():
    from .studies.profile_registry import study_profiles

    entries = _workflow()
    for key, row in study_profiles().items():
        if key in entries:
            raise LanguageError("REGISTRY_DUPLICATE", f"Repeated profile {key}")
        entries[key] = {**row, "family": "study"}
    for key, row in _native().items():
        if key in entries:
            raise LanguageError("REGISTRY_DUPLICATE", f"Repeated compiler fragment {key}")
        entries[key] = row
    for key, row in entries.items():
        if not all(row.get(axis) for axis in AXES) or not row.get("evidence"):
            raise LanguageError("REGISTRY_INCOMPLETE", f"Missing scope or evidence requirement for {key}")
        row["workflow_envelope"] = (key if key in WORKFLOW_PROFILES else
                                    "symbolic-questions/1" if key == "scicert-scientific-investigation/1" else None)
    return dict(sorted(entries.items()))


def _select(items, key, category):
    if key is None:
        return items
    if type(key) is not str or key not in items:
        sample = ", ".join(sorted(items)[:4])
        raise LanguageError("REGISTRY_SELECTION", f"Unknown {category}. Use capabilities for the full list. "
                            f"Available entries include {sample}.")
    return {key: items[key]}


def _command_index(parser):
    from .command_registry import commands
    from .research_record import ACTION

    if parser is None:
        from .cli import parser as make_parser
        parser = make_parser()
    result = commands(parser)
    for name, row in result.items():
        row["recordable"] = name in ACTION
    result["record"]["allowed_commands"] = sorted(ACTION)
    from .studies.bindings import INTERFACES

    for name in ("check-study", "replay-study"):
        result[name]["review_routes"] = {
            "affine-balance/v1": {"required": ["data"], "optional": ["forecast"],
                                  "excluded": ["inputs", "provider"]},
            **{key: {"signature": pin, "required": ["inputs", *(["provider"] if key == "flat-spacetime" else [])],
                     "optional": [], "excluded": ["data", "forecast", *([] if key == "flat-spacetime" else ["provider"])],
                     "scope": "Conditional synthetic method check only."} for pin, key in INTERFACES.items()},
        }
    return result


def registry(*, profile=None, command=None, parser=None):
    """Produce a detached JSON document from the actual installed dispatch sources."""
    if command is not None and profile is not None:
        raise LanguageError("REGISTRY_SELECTION", "Select one profile or one command at a time")
    reports = _profiles()
    commands = _command_index(parser)
    selected = _select(reports, profile, "profile") if command is None else {}
    routes = _select(commands, command, "command") if profile is None else {}
    from . import LANGUAGE_VERSION

    # Preserve CLI spellings for API destinations in a single-profile view.
    # Look up the command itself for required flags and mutual exclusions.
    for key, row in selected.items():
        names = {"study"} if row["family"] == "study" else (
            set(PROOF_COMMANDS) if row["family"] == "compiler-proof" else set(WORKFLOW_COMMANDS))
        if key == "exact-computation/1":
            names.update(("study", "run", "replay"))
        elif key == "scalar-linear-bounded-mean/v1":
            names.update(("certify", "replay-certificate"))
        elif key == "scicert-scientific-investigation/1":
            names.update(("simulate", "estimate", "cycle"))
            # The study profile remains a source-only schedule. Execution
            # requires its own declaration, command and independently selected originals.
            row["simulation"] = {"command": "simulate", "api": "simulate",
                                 "cli_modes": ["scenario"], "api_modes": ["scenario", "custody"],
                                 "receipt_replay": True, "held_reads": False}
            row["inference"] = {"command": "estimate", "api": "estimate", "declaration": "infer",
                                "cli_modes": ["scenario"], "api_modes": ["scenario", "custody"],
                                "receipt_replay": True, "held_reads": False,
                                "outcomes": ["RETAINED", "EMPTY", "TRUNCATED", "INCONCLUSIVE", "REFUSED"]}
            row["cycle"] = {"command": "cycle", "api": "cycle", "declaration": "cycle",
                            "cli_modes": ["scenario"], "api_modes": ["scenario"],
                            "receipt_replay": True, "held_reads": False, "feedback_authorized": False,
                            "outcomes": ["CONTRAST", "INDISTINGUISHABLE", "NO_CHANGE",
                                         "OPEN", "ROLLBACK", "REFUSED"]}
            row["summary"] += (" Use simulate for numerical scenarios, estimate for bounded inverse searches"
                               " and cycle to compare a proposed change against its baseline.")
            row["combinations"].extend([
                {"conditions": "cycle with an authored law or instrument change and preselected design",
                 "scope": "Compare both scenario predictions under matched limits. Inspect the diagnosis and "
                          "replay the receipt using the original source and imports.",
                 "exclusions": ["Held observations", "private scores", "feedback to the editor", "promotion"]},
                {"conditions": "estimate with a named infer declaration and authored scenario",
                 "scope": "Compare models using fit observations and keep every unexcluded alternative. "
                          "Replay the bounded search from the original source, dependencies and receipt.",
                 "exclusions": ["Custody reads from the CLI", "ranking by held data", "assumed uniqueness"]},
                {"conditions": "estimate API with a host-selected custody inventory",
                 "scope": "Recompute fit comparisons using the selected original inputs and fresh host access.",
                 "exclusions": ["Held comparisons", "arbitrary readers", "permission from a retained result"]},
                {"conditions": "simulate with an explicit scenario",
                 "scope": "Compute bounded paths, decisions and model responses. Replay requires the original "
                          "source, dependencies, receipt and any selected trace archive.",
                 "exclusions": ["Custody reads from the CLI", "held observations", "independent validation"]},
                {"conditions": "simulate API with a host-selected custody inventory",
                 "scope": "Compute from admitted prediction inputs using the same checked graph and issue clock.",
                 "exclusions": ["Arbitrary readers", "access inferred from a receipt", "assessment or promotion"]},
            ])
        elif key == "affine-balance/v1":
            names.update(STUDY_COMMANDS)
        elif key == "registered-method/v1":
            names.update(("check-study", "replay-study"))
        if row["workflow_envelope"] and row["family"] == "study":
            names.update(("workflow", "replay-workflow"))
        row["command_references"] = sorted(names)
        row["flags"] = {dest: sorted({flag for name in names for opt in commands[name]["options"]
                                     if opt["dest"] == dest for flag in opt["flags"]})
                        for dest in row["options"]}
    result = {"format": FORMAT, "language": LANGUAGE_VERSION, "axes": list(AXES),
              "scope": SCOPE, "profiles": selected, "commands": routes}
    if command is None and profile is None:
        result["source"] = _source_vocabulary()
    # Make the API and CLI agree on list representation, including tuple defaults.
    return json.loads(_json({**result, "identity": _identity(result)}))


def session_metadata():
    """A small vocabulary reference. No file paths, actions or observation privileges."""
    from .investigation_forms import FORMS

    return {"format": EDITOR, "registry": FORMAT, "lookup": "capabilities --editor",
            "forms": sorted(FORMS), "workflow_profiles": list(WORKFLOW_PROFILES)}


def editor_metadata(*, profile=None, command=None, parser=None):
    from .agent_session import ACTIONS
    from .investigation import READS

    view = registry(profile=profile, command=command, parser=parser)
    return {"format": EDITOR, "registry": FORMAT, "registry_identity": view["identity"],
            "scope": SCOPE, "agent_actions": list(ACTIONS), "inspection_queries": list(READS),
            "profiles": view["profiles"], "commands": view["commands"],
            "source": view.get("source", {}), "execution_authorized": False,
            "observation_access": False, "promotion_authorized": False}


def manual(view):
    """Render the selected installed entries directly. No stale generated file."""
    lines = ["# SciCert language reference", "", view["scope"], "",
             f"Registry `{view['format']}`. Selection `{view['identity']}`."]
    for name, row in view["profiles"].items():
        lines.extend(["", f"## `{name}`", "", row["summary"], ""])
        for axis in AXES:
            lines.append(f"- **{axis.title()}**  {row[axis]}")
        if row["defaults"]:
            lines.extend(["", "Defaults", "", "```json", _json(row["defaults"]), "```"])
        lines.extend(["", "### Related commands", "", ", ".join("`" + c + "`" for c in row["command_references"])])
        if row["flags"]:
            lines.extend(["", "### Options", ""])
            for dest, flags in row["flags"].items():
                lines.append("- " + ", ".join("`" + label + "`" for label in (flags or [dest])))
        for key in ("exclusions", "evidence"):
            if row[key]:
                lines.extend(["", "### " + key.title(), "", *["- " + str(item) for item in row[key]]])
        for pairing in row["combinations"]:
            conditions = pairing["conditions"]
            if isinstance(conditions, list):
                conditions = ", ".join(conditions)
            lines.extend(["", "### " + conditions, "", pairing["scope"]])
            lines.extend("- " + s for s in pairing["exclusions"])
    for name, row in view["commands"].items():
        lines.extend(["", f"## `{name}`", "", row["summary"], "", "```text", row["usage"], "```", ""])
        if row.get("allowed_commands"):
            lines.extend(["Eligible commands include " + ", ".join(row["allowed_commands"]) + ".", ""])
        for route, constraints in row.get("review_routes", {}).items():
            lines.append(f"- `{route}` requires " + ", ".join(constraints["required"]) +
                         " and excludes " + ", ".join(constraints["excluded"]) + ".")
        for group in row["exclusive_groups"]:
            members = [row["options"][i] for i in group["members"]]
            options = [o["flags"][0] if o["flags"] else o["dest"] for o in members]
            lines.append(("- Choose one of " if group["required"] else "- Choose at most one of ")
                         + ", ".join("`" + key + "`" for key in options) + ".")
        for opt in row["options"]:
            spellings = ", ".join(opt["flags"]) or opt["dest"]
            detail = "required" if opt["required"] else "optional"
            if opt["default"] is not None:
                detail += ", default `" + _json(opt["default"]) + "`"
            if opt["choices"]:
                detail += ", choices `" + _json(opt["choices"]) + "`"
            lines.append(f"- `{spellings}` ({detail})  {opt['help']}")
    if "source" in view:
        lines.extend(["", "## Solver coverage", ""])
        for key, route in view["source"]["solver_coverage"].items():
            if isinstance(route, dict):
                lines.append(f"- {key}. {route['scope']} {route['limits']}")
                lines.append("  Automatic choices include " + ", ".join(route["automatic"]) + "."
                             if route["automatic"] else "  Automatic selection is unavailable.")
                lines.append("  Manual requests include " + ", ".join(route["manual"]) + ".")
                lines.append("  Exclusions include " + ", ".join(route["excludes"]) + ".")
        lines.extend(["", "## Source forms", ""])
        for key, row in view["source"]["investigation_forms"].items():
            fields = ", ".join(f"{k}={v}" for k, v in row["fields"].items())
            lines.append(f"- `{key}({fields})` → {row['result']}. Effect `{row['effect']}`.")
    return "\n".join(lines) + "\n"
