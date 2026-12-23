"""Describe the sources actually checked for prediction and assessment."""
from __future__ import annotations

from ..ast import LanguageError, export
from ..modules import digest


def _consumers(spec, guards, issue):
    """Name the actual program for each decision, including projected stages."""
    roles = {key: {"role": "prediction" if key in issue else "assessment",
                   "compiled_identity": spec["issue_compilation" if key in issue
                                             else "assessment_compilation"]}
             for key in spec["dependencies"]}
    # Standalone guards run on prefixes. The series runner instead
    # requests the guard binding in the corresponding member program.
    if "series" not in spec:
        for key, identity in guards.items():
            roles[key] = {"role": "prediction guard" if key == "admissible" else "assessment guard",
                          "compiled_identity": identity}
    for row in spec.get("checkpoints", ()):
        roles[row["guard"]] = {"role": "checkpoint guard", "compiled_identity": row["guard_compilation"]}
        roles[row["binding"]] = {"role": "checkpoint", "compiled_identity": row["compilation"]}
    cohort = spec.get("cohort", {})
    if cohort.get("enabled"):
        stages = cohort["stages"]

        def block(key, role):
            roles[key] = {"role": "cohort " + role, "compiled_identity": stages[role]["compilation"]}

        block("result", "prediction")
        block("baseline", "prediction")
        block("comparable", "comparable")
        block(cohort["contribution"], "contribution")
        for key in tuple(roles):
            if roles[key]["role"] == "assessment":
                block(key, "reduction")
    if "series" in spec:
        series = spec["series"]
        roles[series["roster"]] = {"role": "roster", "compiled_identity": spec["issue_compilation"]}
        roles[series["contribution"]]["role"] = "unit contribution"
        for key in roles:
            if roles[key]["role"] == "assessment" and key != "comparable":
                roles[key] = {"role": "series reduction", "compiled_identity": series["reduction"]["compilation"]}
    return roles


def _libraries(spec):
    """Keep selections on reviewed exports and retain every other module pin."""
    libraries = spec.get("standard_sources", ())
    if "standard_source" in spec:
        if "standard_sources" in spec:
            raise LanguageError("STUDY_LIBRARY", "Ambiguous standard source selection")
        libraries = (spec["standard_source"],)
    rows = [{k: v for k, v in lib.items() if k != "source"} for lib in libraries]
    selected = {(row["module"], row["version"]): row["source_sha256"] for row in rows}
    for lib in spec.get("libraries", ()):
        key = lib["name"], lib["version"]
        if key not in selected:
            rows.append({"module": lib["name"], "version": lib["version"], "source_sha256": lib["source_sha256"]})
        elif selected[key] != lib["source_sha256"]:
            raise LanguageError("STUDY_LIBRARY", f"Conflicting original for {key[0]}@{key[1]}")
    return rows


def _phase_locks(spec):
    pins = {phase: digest(lock) for phase, lock in spec.get("module_locks", {}).items()}
    for phase in ("prediction", "assessment"):
        legacy = spec.get(phase + "_lock")
        if legacy is not None and pins.setdefault(phase, legacy) != legacy:
            raise LanguageError("STUDY_LIBRARY", f"Conflicting {phase} module locks")
    return pins


def inspect_stages(root, dependencies):
    """Inspect a parsed original without executing the policy or reading assets."""
    from . import evidence_program

    # Lowering inspects its own pure prefixes. Never select a second closure
    # or re-enter the staged compiler while checking one of those prefixes.
    if evidence_program.selected(root) is None:
        return dependencies, None
    from ..scientific_proposals import study_model_source
    from . import _source

    body = study_model_source(root.source, root=root)
    controlled = root.source if body != root.source else None
    model = _source(body) if controlled is not None else root
    study = evidence_program.selected(model)
    if study is None:
        raise LanguageError("STUDY_PROFILE", "Keep the staged study before the procedure")
    originals = evidence_program.selected_sources(model, dependencies)
    guards = {}
    # The authored source triggers both edit isolation and the static
    # procedure check. No policy choices are requested on this path.
    spec, *_ = evidence_program.lower_stages(model, study, dependencies=originals,
                                            authored_source=controlled, guard_identities=guards)
    report = {key: spec[key] for key in ("profile", "charter", "issue_compilation", "assessment_compilation",
                                         "model", "evaluator", "decision_rule", "proposal_control")
              if key in spec}
    report.update(name=study["name"], source_sha256=root.source_sha256, span=export(study.span),
                  model_source_sha256=model.source_sha256, authored_source_sha256=root.source_sha256,
                  procedure_present=controlled is not None, specification=spec,
                  consumers=_consumers(spec, guards, evidence_program.ISSUE),
                  libraries=_libraries(spec), phase_locks=_phase_locks(spec),
                  execution_authorized=False, reads=[])
    if "checkpoints" in spec:
        from .checkpoints import access_order

        report["access_order"] = access_order(spec)
    return originals, report


def describe_stages(study):
    """Render either the original nested report or the stage summary."""
    spec = study.get("specification", study)
    charter = spec["charter"]
    yield "Staged study " + study["name"]
    for field in ("question", "assumptions", "support", "tolerance", "discriminator"):
        yield "  " + field.capitalize() + "  " + charter[field]
    yield "  Prediction " + spec["issue_compilation"]
    yield "  Assessment " + spec["assessment_compilation"]
    for row, phase in zip(spec.get("checkpoints", ()), study.get("access_order", [])[1:]):
        yield ("  At " + phase["phase"] + " admit " + ", ".join(phase["files"])
               + " under " + row["guard"] + " and freeze " + row["binding"])
    if study.get("access_order"):
        final = study["access_order"][-1]
        yield "  Reserved until " + final["phase"] + "  " + ", ".join(final["files"])
    libraries = study["libraries"] if "libraries" in study else _libraries(spec)
    for lib in libraries:
        yield "  Library " + lib["module"] + "@" + lib["version"] + " " + lib["source_sha256"]
    if "proposal_control" in spec:
        yield "  Separate proposal program (static only) " + spec["proposal_control"]["compilation"]
    elif study.get("procedure_present"):
        yield "  Separate proposal program (static only)"
    yield "  Source only. Observations, examples, proofs and proposal choices remain unevaluated."


def applicability(module, name):
    """Retain the staged library interface with a single set of scope notes."""
    from ..source_library import applicability as describe_scope

    return describe_scope(module, name)
