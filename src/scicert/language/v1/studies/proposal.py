"""Compile a bounded one-source proposal without obtaining any study capability."""
from dataclasses import asdict, dataclass

from scicert.core.codec import raw_digest

from ..compiler import decode_json, digest
from ..edits import demand
from ..scientific_proposals import prepare

PROFILE = "scicert-study-proposal-preview/1"


@dataclass(frozen=True)
class StudyProposal:
    report: dict
    candidate_source: bytes | None = None


def _model_scope(policy):
    if policy.model.role == "evidence-model":
        from ..scientific_proposals import evidence_study

        module, lowered = policy.model.checked_study()
        spec, (_, predictor), (_, reviewer), _, _ = lowered.staged()
        study = evidence_study(module)
        site = spec["charter"]["edit"]
        return {
            "source_sha256": module.source_sha256, "compilation": predictor["identity"],
            "module": module.name, "version": module.version, "role": policy.model.role,
            "module_lock": digest(predictor["lock"]), "inputs": predictor["inputs"],
            "study": study["name"], "edit": site, "decision": spec["charter"]["decision"],
            "specification": spec,
            "assessment": {"compilation": reviewer["identity"], "module_lock": digest(reviewer["lock"]),
                           "inputs": reviewer["inputs"], "observations": sorted(spec["observations"])},
            "declarations": [
                {"name": name, "category": "study-binding", "dependencies": refs,
                 "depends_on_edit": site in refs} for name, refs in spec["dependencies"].items()
            ],
        }
    _, artifact = policy.model.checked()
    graph = artifact.get("scientific")
    rows = () if graph is None else graph["nodes"]
    return {
        "source_sha256": artifact["source_sha256"], "compilation": artifact["identity"],
        "module": artifact["module"], "version": artifact["version"], "role": policy.model.role,
        "module_lock": digest(artifact["lock"]), "inputs": artifact["inputs"],
        "study": None if graph is None else graph["study"],
        "declarations": [
            {"name": row["name"], "category": row["category"], "identity": row["identity"],
             "origin": row["origin"], "effects": row["effects"], "roles": row["effective_roles"],
             "dependencies": row["dependencies"]}
            for row in rows
        ],
    }


def _affected(before, after, strategy):
    if strategy:
        return []
    if after["role"] == "evidence-model":
        return [row["name"] for row in after["declarations"] if row["depends_on_edit"]]
    prior = {(row["category"], row["name"], row["identity"]) for row in before["declarations"]}
    return [row["name"] for row in after["declarations"]
            if (row["category"], row["name"], row["identity"]) not in prior]


def inspect(source, dependencies=(), *, proposal=None):
    """Describe the existing source menu or retype one immutable candidate."""
    from ..research_record import note_originals

    parent = prepare(source, dependencies)
    note_originals(source, parent.model.dependencies)
    before = _model_scope(parent)
    state = decode_json(parent.state)
    report = {"format": PROFILE, "status": "MENU", "source_sha256": raw_digest(source),
              "policy": parent.identity, "model": before,
              "procedure": {"source_sha256": raw_digest(parent.procedure.source),
                            "identity": parent.procedure.identity, "attempts": parent.attempts,
                            "menu_steps": parent.menu_steps},
              "choices": [asdict(item) | {"current": item.value == state[item.node]}
                          for item in parent.choices], "candidate": None, "execution_authorized": False,
              "measurement_authorized": False, "training_authorized": False,
              "promotion_authorized": False, "deployment_authorized": False}
    candidate = None
    if proposal is not None:
        demand(type(proposal) is str, "OPTION", "use BINDING=MODE")
        site, _, mode = proposal.partition("=")
        demand(site and len(mode) <= 18 and mode.isascii() and mode.isdecimal()
               and str(int(mode)) == mode, "OPTION", "use BINDING=MODE with an exact nonnegative integer")
        choices = [item for item in parent.choices if (item.node, item.value) == (site, int(mode))]
        demand(len(choices) == 1, "CHOICE", "choose a binding and mode from the original menu")
        choice, = choices
        revised = parent.preview(choice)
        strategy = choice.kind == "procedure"
        after = before if strategy else _model_scope(revised)

        from ..source_review import diff_sources

        old = parent.procedure if strategy else parent.model
        new = revised.procedure if strategy else revised.model
        staged = parent.model.role == "evidence-model"
        if staged:
            from .source_plan import inspect_study

            plan = inspect_study(revised.source, parent=parent.source,
                                 dependencies=revised.model.dependencies,
                                 parent_dependencies=parent.model.dependencies)
            # The paired plan always reports model staleness. A procedure
            # edit also needs the actual diff in the isolated strategy.
            impact = plan["change"]["delta"]
        if not staged or strategy:
            impact = diff_sources(old.source, new.source, before_dependencies=old.dependencies,
                                  after_dependencies=new.dependencies, preview=True)
        candidate = revised.source
        affected = _affected(before, after, strategy)
        report.update(status="TYPED_CANDIDATE", candidate={
            "source_sha256": raw_digest(candidate), "policy": revised.identity, "option": asdict(choice),
            "model": after, "procedure": revised.procedure.identity, "source_impact": impact,
            "affected_scientific_declarations": plan["change"]["stale"] if staged else affected,
        })
        if staged:
            report["candidate"].update(affected_bindings=affected, change=plan["change"], reads=plan["reads"],
                                       evidence_impact=plan["change"]["evidence_impact"])
    return StudyProposal({**report, "identity": digest(report)}, candidate)


def display(report):
    lines = [f'{report["status"]}  {report["model"]["module"]}']
    if report["candidate"] is None:
        lines.extend(f'{row["node"]}={row["value"]}  {row["kind"]}  {row["alternative"]}'
                     + (" (current)" if row["current"] else "") for row in report["choices"])
    else:
        candidate = report["candidate"]
        option = candidate["option"]
        lines.append(f'{option["node"]}={option["value"]}  {option["kind"]}  {option["alternative"]}')
        lines.append(f'Candidate {candidate["source_sha256"]}')
        lines.extend(f'Review {name}' for name in candidate["affected_scientific_declarations"])
    return "\n".join(lines)
