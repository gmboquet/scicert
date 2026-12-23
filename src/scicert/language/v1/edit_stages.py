"""Localized evidence dependencies from an already inspected evidence-study/1.

Declaration dependencies live in the ordinary source review. This overlay adds
the custody and policy edges that cannot be recovered from free variables.
Constructing it never resolves another module or requests an observation.
"""


def _pick(row, *keys):
    return {key: row[key] for key in keys if key in row}


def _registration(spec):
    """Separate the issue-time partition from held pairing and reduction."""
    cohort = spec.get("cohort", {})
    if cohort.get("enabled"):
        inputs = spec["inputs"]
        policy = _pick(cohort, "enable", "enabled", "roster", "population", "group",
                       "members", "groups", "width", "cutoff")
        policy["parts"] = {k: n for k, n in cohort["parts"].items() if k in inputs}
        # Preserve independent lineage checks among predictors even where
        # an eventual comparison group also includes a held identifier.
        policy["exclusive"] = [[path for path in group if path.split(".")[0] in inputs]
                               for group in cohort["exclusive"]]
        policy["exclusive"] = [group for group in policy["exclusive"] if group]
        return {"mode": "cohort", **policy}, [cohort["enable"]], [cohort["roster"]]
    if series := spec.get("series"):
        policy = _pick(series, "population", "header", "key", "roster", "exclusive",
                       "maximum_members", "unit_bytes", "file_bytes")
        return {"mode": "series", **policy}, [series["header"], series["roster"]], []
    return {"mode": "individual"}, [], []


def stage_nodes(review):
    """Return a dependency overlay. Only the adoption boundary binds all byte pins."""
    staged = review.check.get("evidence_study")
    if staged is None:
        return {}
    spec = staged["specification"]
    charter = spec["charter"]
    root = f"{review.root.name}@{review.root.version}."
    owner = root + staged["name"]
    scope = owner + "#stage:"
    nodes = {}

    def add(name, kind, meaning, *, parents=(), declarations=(), roles=(), slots=()):
        needs = {scope + p for p in parents}
        needs.update(root + d for d in declarations)
        nodes[scope + name] = {"kind": kind, "requires": sorted(needs), "meaning": meaning,
                               "roles": sorted(set(roles)), "slots": sorted(set(slots))}
        return name

    checkpoints = spec.get("checkpoints", ())
    final = sorted(spec.get("final_observations", spec["observations"]))
    schema = spec["inputs"] | spec["observations"]
    cohort = spec.get("cohort", {})
    partition = cohort if cohort.get("enabled") else spec.get("series")
    prior = "issue"
    release = {}
    schedule = []
    for checkpoint in checkpoints:
        entry = _pick(checkpoint, "guard", "binding", "opens")
        entry["after"] = prior
        release.update(dict.fromkeys(entry["opens"], prior))
        schedule.append(entry)
        prior = "checkpoint:" + entry["binding"]
    release.update(dict.fromkeys(final, prior))

    for key, table in schema.items():
        held = key in release
        role = "after_matching_issue" if held else "before_issue"
        if held and release[key] != "issue":
            role = "after_checkpoints" if key in final else "after_matching_checkpoint"
        add("slot:" + key, "held_original" if held else "predictor_original",
            {"table": table, "after": release.get(key)}, declarations=[key],
            roles=[role], slots=[table["file"]])
    add("split", "exposure_order",
        {"inputs": sorted(spec["inputs"]), "checkpoints": schedule, "final": final},
        declarations=["assessment_phase"], roles=["before_issue", "after_matching_issue"])
    add("support", "scientific_support", _pick(charter, "question", "support", "assumptions"))
    add("limits", "execution_limits", spec["options"], roles=["prediction", "assessment"])

    policy, names, slots = _registration(spec)
    inputs = ["slot:" + k for k in spec["inputs"]]
    add("registration", "registration", policy, parents=["support", *inputs],
        declarations=names, slots=slots, roles=["before_issue"])
    add("admissible", "prediction_guard", {}, declarations=["admissible"],
        parents=["registration"], roles=["prediction guard"])
    add("intervention", "model_edit", _pick(charter, "edit", "method", "expected"),
        declarations=[charter["edit"]], roles=["prediction"])
    for name, branch in (("result", ["intervention"]), ("baseline", [])):
        add(name, "prediction" if branch else "baseline", {}, parents=["admissible", *branch],
            declarations=[name], roles=[staged["consumers"][name]["role"]])
    add("issue", "matched_prediction", {}, parents=["limits", "result", "baseline"],
        roles=["prediction"])

    # A checkpoint freezes the preceding issue before the next observation
    # becomes eligible. Never feed a later slot into an earlier prefix.
    for entry in schedule:
        guard = entry["guard"]
        binding = entry["binding"]
        gates = ["slot:" + k for k in entry["opens"]]
        gate = add("guard:" + guard, "checkpoint_guard", {"opens": entry["opens"]},
                   parents=gates, declarations=["assessment_phase", guard], roles=["checkpoint guard"])
        add("checkpoint:" + binding, "checkpoint", entry, parents=[entry["after"], gate],
            declarations=[binding], roles=["checkpoint"])

    pairing = _pick(partition or {}, "parts", "exclusive", "reference")
    add("held", "held_release", pairing,
        parents=["split", prior, *("slot:" + key for key in final)], roles=["after_matching_issue"])
    # The eligibility formula is independent of prediction values. Its use
    # during assessment is downstream of the actual release chain.
    observed = set(spec["dependencies"]["comparable"])
    comparisons = ["slot:" + key for key in spec["observations"] if key in observed]
    add("comparable", "assessment_guard", {**_pick(charter, "observation"), **pairing},
        parents=["registration", *comparisons], declarations=["assessment_phase", "comparable"],
        roles=[staged["consumers"]["comparable"]["role"]])
    matched = ["held", "comparable"]
    if partition:
        name = partition["contribution"]
        add("contribution", "paired_contribution", {"binding": name},
            parents=matched, declarations=[name], roles=[staged["consumers"][name]["role"]])
        matched = ["contribution"]
    add("effect", "reduction" if partition else "paired_effect", _pick(charter, "inference"),
        parents=matched, declarations=["effect"], roles=[staged["consumers"]["effect"]["role"]])
    tests = ["satisfied"]
    if spec["decision_rule"] == "explicit-contrast/1":
        tests.extend(("contradicted", "evidence_gap"))
    if "resolution" in spec:
        tests.append(spec["resolution"])
    add("decision", "decision_rule",
        {**_pick(spec, "decision_rule", "resolution", "gap_basis"), **_pick(charter, "decision", "tolerance")},
        parents=["effect"], declarations=tests, roles=["assessment"])
    add("revision", "revision_rule", _pick(charter, "discriminator", "stop"),
        parents=["decision"], declarations=["revision"], roles=["assessment"])

    for i, focus in enumerate(spec.get("focus", ())):
        add(f"focus:{i}", "reported_quantity", _pick(focus, "label", "steps", "type", "path"),
            parents=[focus["binding"]], roles=[staged["consumers"][focus["binding"]]["role"]])
    if procedure := spec.get("proposal_control"):
        # The isolated procedure identity, attempt cap and limits are independent
        # of model edits. Attempt history can depend on both halves.
        local = _pick(procedure, "profile", "procedure", "procedure_source_sha256",
                      "compilation", "attempts", "limits")
        boundary = next(d.span.start for d in review.root.declarations
                        if d.kind == "let" and d["name"] == "proposal_control")
        members = [d["name"] for d in review.root.declarations
                   if d.span.start >= boundary and d.get("name") and root + d["name"] in review.nodes]
        add("procedure", "proposal_control", local, declarations=members, roles=["procedure"])
        add("attempts", "attempt_history", {"retain_failed_alternatives": True},
            parents=["procedure", "revision", "limits"], roles=["procedure", "assessment"])

    # A retained definition can never transfer an adopted plan or a receipt.
    # Only a fresh external comparison can establish an adopted history.
    adoption = _pick(staged, "authored_source_sha256", "model_source_sha256", "phase_locks",
                     "issue_compilation", "assessment_compilation")
    adoption.update(_pick(spec, "profile", "contract_format", "library_policy"))
    adoption["approval_inferred"] = False
    add("adoption", "plan_binding", adoption, parents=[k[len(scope):] for k in nodes],
        declarations=[staged["name"]], roles=["prediction", "assessment"])
    return nodes
