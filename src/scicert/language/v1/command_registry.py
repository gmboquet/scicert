"""Read-only command catalogue built from the installed language CLI parser.

Keep descriptions here only where the original parser omitted them. Argument
shape, choices, groups, aliases and defaults come directly from argparse.
"""
from __future__ import annotations

import argparse
from pathlib import Path

from .ast import LanguageError


SUMMARIES = {
    "cycle": "Compare a scenario revision with its baseline without opening held observations.",
    "estimate": "Run or replay bounded inference from fit evidence and report the remaining alternatives.",
    "simulate": "Run or replay a declared investigation scenario without reading held observations.",
    "parse": "Read a source module and show its syntax tree without evaluating it.",
    "check": "Resolve imports and check the types and obligations of a source module.",
    "compile": "Write a typed compilation artifact for the supplied source and imports.",
    "validate-compilation": "Check a compilation artifact against the original source and imports.",
    "run": "Evaluate a selected source binding under explicit limits and save its receipt.",
    "run-compiled": "Validate the supplied compilation and evaluate its selected binding.",
    "replay": "Reconstruct an execution from its original source, inputs and retained receipt.",
    "certify": "Check the adopted proof request and save the resulting certificate.",
    "replay-certificate": "Recheck a certificate against the original source and adopted request.",
}

# A shared description applies only to arguments with the same meaning. Where
# one spelling has several roles, resolve the command or metavar first.
_ARGUMENTS = {
    "source": "Original SciCert source file for this command.",
    "dependency": "Original imported module source file. Repeat for additional imports.",
    "module": "Qualified module name to publish in the package manifest.",
    "version": "Exact source version of the module to publish.",
    "package_root": "Directory containing the source library to include in the manifest.",
    "module_lock": "Original lock file identifying the source and its complete import graph.",
    "output": "Destination for the command's result. Choose a new path.",
    "output_directory": "New directory for the publication and its supporting files.",
    "directory": "Directory for the projection archive to publish or reconstruct.",
    "inputs": "File containing the exact input values for the selected source.",
    "binding": "Name of the source declaration to evaluate or verify.",
    "receipt": "Previously retained record to read or compare with a fresh result.",
    "artifact": "Typed compilation artifact to check against the original source.",
    "backend": "Checker to use for the adopted certificate request.",
    "template": "Starter to use for the new study. Use --list to see its required inputs.",
    "max_steps": "Maximum evaluation steps for this execution.",
    "max_depth": "Maximum nesting depth for evaluation and checked values.",
    "max_elements": "Maximum size of checked collections and text values.",
    "max_bits": "Maximum bit length of an exact numerator or denominator.",
    "max_calls": "Maximum number of function calls during evaluation.",
    "max_trace_events": "Maximum number of trace events during evaluation.",
    "tensor_plan": "Plan describing how exposed files are projected into typed tensors.",
    "inquiry_plan": "Plan selecting the exposed inquiry history and procedure records.",
    "calibration_plan": "Plan specifying the calibration roster and its exposed inputs.",
    "procedure": "Procedure selected from the inquiry history. Repeat for each selected procedure.",
    "exposed_file": "Bind an exposed slot to its original file. Repeat for all declared slots.",
    "review_manifest": "Independently chosen manifest digest for reconstructing an existing projection.",
    "width": "Number of aligned input rows in each scan block.",
    "data": "Bind the study's named data source to a CSV file as NAME=CSV.",
    "forecast": "Saved prediction object to compare with the observed study outcome.",
    "protocol": "Adopted exploration protocol governing both source revisions.",
    "first_source": "First source revision to run under the adopted protocol.",
    "revised_source": "Revised source to run on the same public input.",
    "public_input": "Public input file shared by the two revisions.",
    "before": "Earlier source revision for comparison.",
    "after": "Revised source for comparison.",
    "before_dependency": "Imported module file belonging to the earlier revision.",
    "after_dependency": "Imported module file belonging to the revised source.",
    "id": "Request identifier for this attempt in the agent journal.",
    "limit": "Maximum number of attempts in the authoring session.",
    "editable": "Expression site the agent may propose changing. Repeat to expose more sites.",
    "operation": "Read operation for inspect. Use discover to list available operations.",
    "target": "Declaration or claim address to inspect. The overview lists available addresses.",
    "site": "Restrict the investigation to this observation site.",
    "expression": "Replacement expression for the proposed edit at --site.",
    "prediction": "Expected effect of the edit, recorded before evaluation.",
    "adverse": "Distinct observation that would count against the predicted effect.",
    "prior": "Identifier of the earlier attempt to preview or retrieve.",
    "field": "Restrict the investigation to this released field.",
    "start": "Earliest released time coordinate to include.",
    "end": "Latest released time coordinate to include.",
    "json": "Emit the investigation report as JSON.",
    "ask": "Read operation to perform. The overview lists operations and target addresses.",
    "interactive": "Read successive investigation questions from standard input.",
    "journal": "Journal recording the reserved physical dispatch and its outcome.",
    "selection": "Original independent selection of the records and scope to review.",
    "request": "Original request file defining the target and assumptions to use.",
    "logic_source": "Original logic module imported by the study.",
    "attachment": "Original supporting evidence file. Repeat for additional originals.",
    "proof_source": "Destination for the generated Lean source. Choose a new .lean file.",
    "publication": "Original publication selected for independent review.",
    "runtime_policy": "Host policy governing the measured certificate run.",
    "trust": "Independently selected trust snapshot for checking signed evidence.",
    "evaluation_time": "Host-selected evaluation time in Unix seconds.",
    "max_age": "Maximum permitted age of the selected trust evidence in seconds.",
    "interpretation": "Adopted interpretation of the analytical worksheet.",
    "worksheet": "Original worksheet containing the rational calculations.",
    "native_source": "Native source corresponding to the adopted worksheet.",
    "route": "Evidence route for assessing the supplied original.",
    "verification_seconds": "Time budget in seconds for verifying the supplied result.",
    "manifest": "Manifest of the original publication to reconstruct or review.",
    "history_binding": "Declaration naming the history used for each ensemble case.",
    "case_source": "Pair each case identifier with its independently selected source digest.",
    "packet": "Original intended-use packet containing the history and discrepancy evidence.",
    "method": "Selected method document describing the schedule calculation.",
    "report": "Selected report covering the temporal schedule.",
    "store": "Directory of original evidence files addressed by their identities.",
    "retained": "Saved runtime transition report to compare with the reconstructed report.",
    "environment_root": "Root directory of the independently selected proof environment.",
    "environment_manifest": "Manifest listing the approved proof environment files.",
    "seconds": "Time budget in seconds for the kernel audit.",
    "adoption": "Original adoption record selecting the competing history problem.",
    "claim_declaration": "Name of the claim declaration to include in the proof inputs.",
    "approval": "Independent approval record for the supplied proof materials.",
    "plan": "Adopted shot plan specifying the experiment and required accounting.",
    "log": "Original record of the measured shots.",
    "attestation": "Signed account of the experiment and its shot log.",
    "signature": "Detached signature for the experiment attestation.",
    "trust_snapshot": "Host-selected snapshot for verifying the signer and trust policy.",
    "certificate_request": "Adopted certificate request for the workflow target.",
    "category": "Register a categorical answer using a slot, binding, operator and output.",
    "interval_set": "Register an interval-set answer for the specified binding, operator and output.",
    "point": "Register a point answer with its unit and absolute error tolerance.",
    "enclosure": "Register an enclosing interval with its unit and maximum width.",
    "task": "Original answer task path and its independently selected digest.",
    "answer_file": "File containing submitted answers to the selected task.",
    "answer_source": "Source module computing answers to the selected task.",
    "answer_dependency": "Imported module file required by the submitted answer source.",
    "max_approval_age": "Maximum permitted age of the host approval in seconds.",
    "profile": "Select a language profile to inspect.",
    "command": "Show the invocation, arguments and defaults for one language command.",
    "editor": "Emit language information for editor integration.",
    "manual": "Render the language reference for human readers.",
}

_COMMAND_ARGUMENTS = {
    ("cycle", "source"): "Original scenario source with a proposed law or instrument change.",
    ("cycle", "binding"): "Name of the cycle declaration. Required when several are present.",
    ("cycle", "json"): "Print the full scenario receipt with both arms, diagnosis and resource usage.",
    ("cycle", "output"): "Save the JSON scenario receipt to a new file.",
    ("cycle", "replay"): "Recompute both arms from the original source and imports and compare this receipt.",
    ("estimate", "source"): "Original source with a declared scenario for inference. Host custody requires the API.",
    ("estimate", "binding"): "Name of the infer declaration. Optional when there is only one.",
    ("estimate", "json"): "Print the complete search receipt, including the remaining alternatives.",
    ("estimate", "output"): "Save the full JSON search receipt to a new file.",
    ("estimate", "replay"): "Repeat the bounded search from its originals and compare this saved receipt.",
    ("simulate", "source"): "Original source with a named scenario simulation. Host custody requires the API.",
    ("simulate", "binding"): "Name of the simulate declaration. Optional when there is only one.",
    ("simulate", "json"): "Print the complete simulation receipt instead of the grid and decision summary.",
    ("simulate", "output"): "Save the complete JSON receipt to a new file outside the trace directory.",
    ("simulate", "trace_directory"): "Private trace directory. Choose a new one for a fresh calculation.",
    ("simulate", "resume"): "Resume only from this checkpoint digest in the same trace directory.",
    ("simulate", "pause_after"): "Pause after N newly committed trace segments. Requires --trace-directory.",
    ("simulate", "segment_size"): "Use N events per trace segment (default 32). Keep the size fixed for resume and replay.",
    ("simulate", "replay"): "Recompute from the originals and compare this receipt. Supply the original trace directory when used.",
    ("trace-checkpoint", "directory"): "Archive containing the interrupted trace or ordered scan.",
    ("agent", "journal"): "Persistent journal binding attempts and proposals to this authoring session.",
    ("agent", "site"): "Exposed expression site to edit, or the observation site to inspect.",
    ("inspect", "artifact"): "Saved compilation, execution, certificate or scientific record to inspect.",
    ("publish-moving-box-ensemble-proof-inputs", "case_source"):
        "Supply a case identifier, original source path and independently selected source digest.",
}

_LEAN = {
    "lean": "Host-approved Lean executable for checking generated proofs.",
    "lean_dependencies": "Pinned dependency directory for the selected Lean installation.",
    "proof_store": "Directory for retaining the generated proof artifacts.",
    "proof_environment_root": "Root directory of the approved Lean environment.",
    "proof_environment_manifest": "Manifest describing the approved Lean environment files.",
}

# Only registered originals may receive an inferred digest description.
_DIGEST_ROLES = {
    "tensor_plan": "tensor projection plan", "selection": "selection record",
    "inquiry_plan": "inquiry history plan", "calibration_plan": "calibration plan",
    "inputs": "exact input bytes", "request": "original request", "source": "original source",
    "runtime_policy": "runtime policy", "trust": "trust snapshot", "module_lock": "module lock",
    "manifest": "publication manifest", "proof_manifest": "proof input manifest",
    "proof_request": "proof request", "ensemble_manifest": "ensemble publication manifest",
    "packet": "intended-use packet", "method": "schedule method", "report": "schedule report",
    "retained": "retained report", "plan": "adopted plan", "publication": "publication",
    "environment": "proof environment manifest", "adoption": "adoption record",
    "approval": "independent approval",
}


def _description(name, action):
    if action.help and action.help != argparse.SUPPRESS and action.help.strip():
        return action.help
    spelling = action.option_strings[0] if action.option_strings else action.dest
    key = spelling.lstrip("-").replace("-", "_")
    if key == "request" and action.metavar == "BINDING=PATH":
        return "Associate one source binding with its independently selected request file as BINDING=PATH."
    if key == "request_sha256" and action.metavar == "BINDING=SHA256":
        return "Supply the independent digest for the corresponding binding as BINDING=SHA256."
    if (name, key) in _COMMAND_ARGUMENTS:
        return _COMMAND_ARGUMENTS[name, key]
    if key in _ARGUMENTS:
        return _ARGUMENTS[key]
    if key in _LEAN:
        return _LEAN[key]
    if key.startswith("history_") and key[8:] in _LEAN:
        return "For history proofs only. " + _LEAN[key[8:]]
    role, _, suffix = key.rpartition("_")
    if suffix in {"sha256", "digest"} and role in _DIGEST_ROLES:
        return f"Independently selected SHA-256 digest of the {_DIGEST_ROLES[role]}."
    raise LanguageError("COMMAND_REGISTRY", f"Missing argument help for {name} {spelling}")


def _commands_action(parser):
    groups = [a for a in parser._actions if isinstance(a, argparse._SubParsersAction)]
    if len(groups) != 1:
        raise LanguageError("COMMAND_REGISTRY", "Expected one command selection in the language parser")
    return groups[0]


def document_options(parser: argparse.ArgumentParser) -> argparse.ArgumentParser:
    """Make the same descriptions available through each command's --help."""
    for name, command in _commands_action(parser).choices.items():
        for action in command._actions:
            if action.help is None:
                action.help = _description(name, action)
    return parser


def _json_value(value):
    if value is None or isinstance(value, (str, int, bool)):
        return value
    if isinstance(value, Path):
        return str(value)
    if isinstance(value, (tuple, list)):
        return [_json_value(item) for item in value]
    raise LanguageError("COMMAND_REGISTRY", f"Unsupported argument value of type {type(value).__name__}")


def _option(name, action, group):
    # Preserve separate actions even when they write to the same destination.
    # In particular an empty parent graph differs from omitting the override.
    kinds = {
        argparse._HelpAction: "help",
        argparse._StoreAction: "store",
        argparse._StoreTrueAction: "store_true",
        argparse._StoreFalseAction: "store_false",
        argparse._StoreConstAction: "store_const",
        argparse._AppendAction: "append",
    }
    kind = kinds.get(type(action), type(action).__name__)
    if kind == "SingleInput":
        kind = "single"
    value_type = getattr(action.type, "__name__", "str") if action.nargs != 0 else None
    suppressed = action.default == argparse.SUPPRESS
    return {
        "dest": action.dest,
        "flags": list(action.option_strings),
        "positional": not action.option_strings,
        "help": _description(name, action),
        "type": "sha256" if value_type == "_trace_digest" else value_type,
        "action": kind,
        "repeatable": kind == "append",
        "required": bool(action.required),
        "exclusive_group": group,
        "nargs": action.nargs,
        "metavar": _json_value(action.metavar),
        "choices": None if action.choices is None else _json_value(list(action.choices)),
        "default": None if suppressed else _json_value(action.default),
        "default_suppressed": suppressed,
        "const": _json_value(action.const),
    }


def _usage(command):
    # Avoid wrapping at a machine-dependent terminal width in generated manuals.
    formatter = argparse.HelpFormatter(prog=command.prog, width=1_000_000)
    formatter.add_usage(command.usage, command._actions, command._mutually_exclusive_groups, prefix="")
    return formatter.format_help().strip()


def commands(parser: argparse.ArgumentParser) -> dict:
    """Describe the actual subcommands without parsing arguments or dispatching.

    Option order matches parser declaration order. Each exclusive_group number
    indexes the command's exclusive_groups list. Group members index options,
    which also include positionals and the automatic help action.
    """
    selected = _commands_action(parser)
    summaries = {a.dest: a.help for a in selected._choices_actions}
    result = {}
    for name, command in selected.choices.items():
        summary = summaries.get(name) or SUMMARIES.get(name) or command.description
        if not summary or not summary.strip() or summary == argparse.SUPPRESS:
            raise LanguageError("COMMAND_REGISTRY", f"Missing command summary for {name}")
        indexes = {action: i for i, action in enumerate(command._actions)}
        groups = []
        membership = {}
        for i, group in enumerate(command._mutually_exclusive_groups):
            groups.append({"required": bool(group.required),
                           "members": [indexes[a] for a in group._group_actions]})
            membership.update((a, i) for a in group._group_actions)
        result[name] = {
            "summary": summary,
            "usage": _usage(command),
            "options": [_option(name, a, membership.get(a)) for a in command._actions],
            "exclusive_groups": groups,
        }
    return result
