"""One author source for an exact decision, a subsequent exposed comparison and a revision."""
from __future__ import annotations

from pathlib import Path
import tempfile

from scicert.core.codec import raw_digest
from scicert.core.errors import VerificationError

from ..ast import LanguageError, Span
from ..guard_trace import GuardTrace, describe_refusal
from ..compiler import CEILINGS, _guard_receipt, _prepare, canonical, compile_source, digest, run_compiled
from ..parser import parse
from ..physical_source import _text
from ..runtime import Limits
from ..source_review import _SourceReview, _reachable
from . import REVIEW, _base, _source, contrast, encoded, evidence_focus, portable
from .balance import require
from .adjacent import module_sources
from .evidence_contract import CURRENT, LoweredStudy, read_contract
from .table_inputs import decode_table, table_specs
from .workflow import literal

PROFILE = "evidence-study/1"
TEXT = ("question", "decision", "assumptions", "support", "method", "inference", "observation",
        "tolerance", "edit", "expected", "discriminator", "stop")
ISSUE = ("admissible", "result", "baseline")
ASSESS = ("comparable", "effect", "satisfied", "revision")
DISPOSITION = contrast.PAIR
DEFAULTS = {"max_steps": 100000, "proof": "obligations", "arithmetic": "exact"}


def selected(module):
    """Recognize only an explicit staged study. Lowering owns all admission checks."""
    return next((d for d in module.declarations if d.kind == "scientific" and d["category"] == "study"
                 and any(m.kind == "property" and m["name"] == "assurance"
                         and m["value"].kind == "string" and m["value"]["value"] == PROFILE
                         for m in d["members"])), None)


def editable(module, dependencies):
    """Retype both phases and forbid any second route from switch to reviewer."""
    study = selected(module)
    require(study is not None, "Declare an evidence study for this edit")
    dependencies = selected_sources(module, dependencies)
    spec, _, (body, artifact), _, _ = lower_stages(module, study, dependencies=dependencies, editable=True)
    root = module.name + "@" + module.version + "."
    edit = root + spec["charter"]["edit"]
    review = _SourceReview(body, dependencies, None)
    # A changed forecast may affect a loss. No mode may also change how
    # the measurement is admitted, the parent is computed, or loss is scored.
    edges = {key: deps for key, deps in review.edges.items() if key != root + "result"}
    fixed = [root + name for name in spec["dependencies"] if name != "result"]
    require(edit != root + "result" and edit not in _reachable(fixed, edges),
            "Keep the edit upstream of result and independent of both guards, baseline and assessment", study)
    return spec, artifact


def _inputs(module):
    return {d["name"] for d in module.declarations if d.kind == "input"}


def selected_sources(module, originals):
    """Snapshot the source closure once. Only selective imports may hide unrelated inputs."""
    from ..source_library import study_dependencies

    rows = module_sources(study_dependencies(module, module_sources(originals)))
    parsed = [parse(raw) for raw in rows]
    full = {(node["name"], node["version"]) for parent in (module, *parsed)
            for node in parent.declarations if node.kind == "import" and "only" not in node.fields}
    for item in parsed:
        selective = (item.name, item.version) not in full
        for node in item.declarations:
            require(node.kind in {"import", "record", "enum", "type_alias", "function", "let"}
                    or (selective and node.kind == "input"),
                    "A full library must be pure. Select equations explicitly to exclude unused inputs", node)
            if node.kind == "function":
                require(node["effects"] == ("pure",), "Keep study equation modules pure", node)
    # Selection closure and the guard input sets independently prevent
    # an unselected input from entering either phase.
    return rows


def libraries(root, originals):
    return selected_sources(root, originals)


def _induced(program, root, originals, extra=()):
    review = _SourceReview(program, originals, None)
    def dependencies(name):
        key = root+"."+name
        return {ref.removeprefix(root+".") for ref in _reachable([key], review.edges)}
    return {k: sorted(dependencies(k)) for k in ISSUE+ASSESS+extra}


def _protect_edit(module, study, spec, dependencies):
    from ..scientific_proposals import _literal

    name = spec["charter"]["edit"]
    require(name != "result", "Edit a law upstream of result", study)
    _literal(module, name)
    for origin in (module, *(_source(raw) for raw in dependencies)):
        for node in origin.declarations:
            if (node.kind in ("scientific", "foreign") and node is not study
                    or node.kind == "function" and node["effects"] != ("pure",)):
                raise LanguageError("EDIT_EFFECT", "Keep editable equations and imports pure", node.span)
    # Block the only permitted path through result. A remaining path to the
    # switch would let a change rewrite support, the reference or the score.
    prefix = module.name + "@" + module.version + "."
    review = _SourceReview(module.source[:study.span.start], dependencies, None)
    fixed = set(spec["dependencies"]) - {"result"}
    if "series" in spec:
        fixed.add(spec["series"]["header"])
    if "cohort" in spec:
        fixed.update(spec["cohort"][key] for key in ("enable", "contribution"))
    reached = _reachable([prefix + key for key in fixed], {**review.edges, prefix + "result": set()})
    if prefix + name in reached:
        raise LanguageError("EDIT_SITE", "The editable mode may affect assessment only through result",
                            review.nodes[prefix + name].span)


def lower(module, study, *, dependencies=()):
    """Compatibility view for four-value, single-stage clients."""
    result = lower_study(module, study, dependencies=dependencies)
    require(not result.stages, "Use lower_stages for a study with additional stages", study)
    return result.specification, result.predictor, result.evaluator, result.properties


def lower_stages(module, study, *, dependencies=(), editable=False, authored_source=None, guard_identities=None):
    return lower_study(module, study, dependencies=dependencies, editable=editable,
                       authored_source=authored_source, guard_identities=guard_identities).staged()


def lower_study(module, study, *, dependencies=(), editable=False, authored_source=None, guard_identities=None):
    """Compilation of the predictor excludes the evaluator at the source byte boundary."""
    require(study is selected(module) and study is module.declarations[-1] and all(m.kind == "property" for m in study["members"]),
            "End the file with the evidence study", study)
    props = {m["name"]: m["value"] for m in study["members"]}
    keys = {"assurance", "inputs", "observations", *TEXT}
    defaults = DEFAULTS if "max_calls" not in props else {**DEFAULTS, "max_calls": Limits().max_calls}
    require(len(props) == len(study["members"]) and keys <= props.keys() <= keys | defaults.keys() | {"resolution", "focus", "cohort", "libraries", "series", "checkpoints"},
            "Name the question, decision, assumptions, support, method, inference, observation, tolerance, "
            "edit, expected effect, discriminator, stop rule, inputs and observations", study)
    if "libraries" in props:
        require(_text(props["libraries"]) == "adjacent", "Select adjacent libraries by explicit import", study)
    resolution = _text(props["resolution"]) if "resolution" in props else None
    extra = () if resolution is None else (resolution,)
    charter = {name: _text(props[name]) for name in TEXT}
    require(all(0 < len(v.strip()) <= 2048 for v in charter.values()), "Explain each scientific choice", study)
    opts = {k: literal(props[k]) if k in props else v for k,v in defaults.items()}
    require(opts["arithmetic"] == "exact" and opts["proof"] in ("obligations", "native")
            and all(type(opts[k]) is int and 1 <= opts[k] <= CEILINGS[k]
                    for k in ("max_steps", "max_calls") if k in opts),
            "Use exact arithmetic, positive bounded step and call budgets and an obligations or native proof request", study)
    markers = [d for d in module.declarations if d.kind == "let" and d["name"] == "assessment_phase"]
    require(len(markers) == 1 and _text(markers[0]["value"]) == "development",
            'Put let assessment_phase = "development" before the exposed assessment', study)
    boundary = markers[0].span.start
    before, after = module.source[:boundary], module.source[:study.span.start]
    dependencies = selected_sources(module, dependencies)
    for original in dependencies:
        for member in _source(original).declarations:
            require(member.get("category") != "dataset" or member.get("name") != portable.NAME,
                    "Do not use a packed study as an equation dependency", member)
    for node in module.declarations[:-1]:
        if node.kind == "import":
            require(node.span.start < boundary, "Import equations before the prediction guard", node)
            from ..library_sources import is_packaged
            if "libraries" in props and not is_packaged(node["name"]):
                require("only" in node.fields, "Select adjacent equations with only [...]", node)
        require(node.kind not in ("scientific", "foreign"),
                "External scientific methods require their registered study profile", node)
    _, prediction, predictor, _ = _prepare(before, dependencies)
    _, checked, reviewer, _ = _prepare(after, dependencies)
    tables = table_specs(props["inputs"], predict=True, module=module, checked=prediction)
    evaluation = table_specs(props["observations"], predict=False, module=module, checked=checked)
    require(evaluation and tables and tables.keys().isdisjoint(evaluation), "Separate predictors from observations", study)
    names = [spec["file"] for spec in (*tables.values(), *evaluation.values())]
    require(len(names) == len(set(names)), "Do not alias predictor and assessment files", study)
    declared = {n["name"]: n for n in module.declarations if n.kind in ("let", "function")}
    require(_inputs(module) == tables.keys() | evaluation.keys()
            and {d["name"] for d in module.declarations if d.kind == "input" and d.span.start < boundary} == tables.keys(),
            "Declare each original as an input on the correct side of assessment_phase", study)
    for name in ISSUE + ASSESS:
        require(name in declared and declared[name].kind == "let" and
                (declared[name].span.start < boundary) == (name in ISSUE),
                "Define result and baseline before assessment, then comparable, effect, satisfied and revision", study)
    if resolution is not None:
        require(resolution not in ISSUE + ASSESS and resolution in declared
                and declared[resolution].kind == "let"
                and declared["effect"].span.end <= declared[resolution].span.start
                and declared[resolution].span.end <= declared["satisfied"].span.start,
                "Name a separate Boolean resolution between effect and satisfied", props["resolution"])
    require(charter["edit"] in declared and declared[charter["edit"]].span.start < boundary,
            "Name the exact editable model declaration", props["edit"])
    for name, keys in (("admissible", tables), ("comparable", evaluation)):
        prefix = module.source[:declared[name].span.end]
        guard = compile_source(prefix, dependencies)
        if guard_identities is not None:
            guard_identities[name] = guard["identity"]
        expected = set(tables) | set(keys)
        for key in expected:
            source = predictor if key in tables else reviewer
            require(guard["inputs"].get(key) == source["inputs"].get(key) == reviewer["inputs"].get(key),
                    f"Keep the concrete input type for {key} stable across phases", declared[name])
        require(guard["inputs"].keys() == expected and guard["bindings"][name]["name"] == "Bool",
                f"Declare inputs before the Boolean guard {name}", declared[name])
    require(declared["admissible"].span.end <= min(declared[k].span.start for k in ("result", "baseline"))
            and declared["comparable"].span.end <= min(declared[k].span.start for k in ("effect","satisfied","revision")),
            "Check admissible before prediction and comparable before scoring", study)
    pair = contrast.declarations(declared, resolution, study)
    checkpoint_names = ()
    if "checkpoints" in props:
        from . import checkpoints
        require(not {"cohort", "series"} & props.keys(),
                "Use conditional checkpoints with individual studies", props["checkpoints"])
        rows = checkpoints.declarations(props["checkpoints"], declared, ISSUE + ASSESS + extra + pair)
        checkpoint_names = tuple(name for row in rows for name in row.values())
    edges = _induced(after, module.name+"@"+module.version, dependencies, extra + pair + checkpoint_names)
    if resolution is not None:
        require("effect" in edges[resolution] and not {"revision", "satisfied"} & set(edges[resolution]),
                "Derive resolution from the measured effect before deciding or proposing a revision",
                declared[resolution])
    require(set(tables) <= set(edges["result"]) | set(edges["baseline"]) | set(edges["admissible"])
            and set(evaluation) <= set(edges["effect"]) | set(edges["comparable"]),
            "Each original must contribute to support or calculation", study)
    require(charter["edit"] in edges["result"] and charter["edit"] not in edges["baseline"]
            and tables.keys() & set(edges["result"]) and tables.keys() & set(edges["baseline"]),
            "The editable law must affect the predictor and leave the data-dependent control unchanged", study)
    require(not set(edges["comparable"]) & {"result", "baseline", charter["edit"]},
            "Do not condition comparison eligibility on the candidate or baseline prediction", study)
    require({"result", "baseline"} <= set(edges["effect"]) and evaluation.keys() & set(edges["effect"])
            and "effect" in edges["satisfied"] and "effect" in edges["revision"]
            and evaluation.keys() & set(edges["comparable"]),
            "Compare both actual predictions on measured support. Derive the requirement and next edit from the effect", study)
    for name in ("comparable", "satisfied") + extra:
        require(reviewer["bindings"][name]["name"] == "Bool", f"{name} must be a Boolean", declared[name])
    spec = dict(profile=PROFILE, charter=charter, defaults=defaults, options=opts, inputs=tables,
                observations=evaluation, dependencies=edges, cutoff=boundary, model=raw_digest(before),
                evaluator=raw_digest(after), issue_compilation=predictor["identity"],
                assessment_compilation=reviewer["identity"])
    spec["decision_rule"] = contrast.rule(pair, resolution, declared, reviewer, edges)
    if "libraries" in props:
        spec["library_policy"] = "adjacent"
        spec["roles"] = {"before_issue": sorted(tables), "after_matching_issue": sorted(evaluation)}
    if resolution is not None:
        spec["resolution"] = resolution
    if "focus" in props:
        spec["focus"] = evidence_focus.lower(props["focus"], checked, declared)
    if dependencies:
        # The root differs between phases. Each lock retains the exact closure,
        # original symbol locations, selected names and linked tree for that phase.
        spec["module_locks"] = {"prediction": predictor["lock"], "assessment": reviewer["lock"]}
        spec["libraries"] = [row for row in predictor["lock"]["modules"]
                             if (row["name"], row["version"]) != (module.name, module.version)]
        spec["prediction_lock"] = digest(predictor["lock"])
        spec["assessment_lock"] = digest(reviewer["lock"])
        from ..source_library import standard_selections
        selections = standard_selections(module, dependencies)
        if len(selections) == 1:
            spec["standard_source"] = selections[0]
        elif selections:
            spec["standard_sources"] = selections
    stages = {}
    if checkpoint_names:
        stages = checkpoints.lower(rows, module, declared, reviewer, spec, dependencies)
        if "roles" in spec:
            spec["roles"] = {"before_issue": sorted(tables), "after_matching_issue": spec["checkpoints"][0]["opens"],
                             "after_checkpoints": spec["final_observations"]}
    if "series" in props:
        from . import unit_series
        require(not {"cohort", "focus"} & props.keys(),
                "Use one registered partition and the series unit selector", props["series"])
        spec["series"], stages = unit_series.lower(props["series"], spec, module, checked, after, dependencies)
    if "cohort" in props:
        from . import cohort
        spec["cohort"], stages = cohort.lower(props["cohort"], spec, declared, checked, before, after, dependencies)
    if editable or authored_source is not None:
        _protect_edit(module, study, spec, dependencies)
    if authored_source is not None:
        from ..scientific_proposals import static_control

        spec["proposal_control"] = static_control(authored_source, module.source)
    spec["contract_format"] = CURRENT
    spec["gap_basis"] = ("effect" if "effect" in edges["evidence_gap"] else "support") if pair else None
    return LoweredStudy(read_contract(spec), spec, (before, predictor), (after, reviewer), props, stages)


def _limits(options):
    return Limits(**{k: options[k] for k in ("max_steps", "max_calls") if k in options})


def _execution_failure(item):
    from ..execution_refusal import FORMAT
    fault = item["diagnostic"]
    error = LanguageError(fault["code"], fault["message"], Span(**fault["span"]))
    if "source_sha256" in fault:
        error.source_sha256 = fault["source_sha256"]
    if item["format"] == FORMAT:
        from ..research_record import note_result
        note_result(item, "execution-refusal")
        error.terminal = item
    return error


def _execute(pair, inputs, names, options, dependencies=()):
    source, program = pair
    limits = _limits(options)
    rows = {}
    for name in names:
        item = run_compiled(source, program, inputs=inputs, binding=name, limits=limits, dependencies=dependencies)
        if item["outcome"] != "SUCCESS":
            raise _execution_failure(item)
        rows[name] = item
    return rows


def _adopt_plan(source, study, dependencies, original, pin):
    """Check the externally selected document before opening any scientific table."""
    if original is None and pin is None:
        return None, None
    from ..compiler import MAX_WIRE_BYTES, decode_json
    from ..research_record import note_origin
    from .source_plan import inspect_study

    require(dependencies and type(original) is bytes and 0 < len(original) <= MAX_WIRE_BYTES
            and type(pin) is str and raw_digest(original) == pin,
            "Select the exact saved study plan bytes and their approved SHA-256", study)
    selected = decode_json(original)
    current = inspect_study(source, dependencies=dependencies)
    require(canonical(selected) == canonical(current),
            "The selected plan differs from these originals. Use the reviewed plan without a parent comparison", study)
    note_origin("asset-origin", original, slot="adopted-study-plan")
    # Source the lock from the supplied document, never from current.
    locks = selected["contract"]["module_locks"]
    role = "block" if selected["contract"].get("cohort", {}).get("enabled") else "prediction"
    adoption = {"plan_sha256": pin, "identity": selected["identity"],
                "prediction_lock": digest(locks[role]), "assessment_lock": digest(locks["assessment"])}
    return adoption, canonical(locks[role])


def _certificate(pair, inputs, proof_backend, block, options, dependencies=(), module_lock=None, *,
                 forecast, originals, adoption):
    if proof_backend is None:
        require(options["proof"] != "native", "Choose an installed Lean backend for the requested native proof", block)
        return dict(status="OPEN", scope="compiler correspondence and independent physical premises")
    require(not dependencies or module_lock is not None,
            "Select the reviewed original study plan before native prediction", block)
    from ..compiler_native import certify_native
    store = proof_backend.artifact_directory
    require(store is not None, "Select a host proof store for the generated certificate", block)
    # Keep the exact tagged request from the forecast independent of the
    # values re-encoded by the native bridge. CSV decoding stays a host premise.
    request = canonical(forecast["inputs"])
    destination = Path(tempfile.mkdtemp(prefix="study-", dir=store))/"Prediction.lean"
    try:
        result = certify_native(pair[0], proof_backend=proof_backend, proof_source=destination,
                                compilation=pair[1], dependencies=dependencies, inputs=inputs,
                                input_request=request, module_lock=module_lock,
                                limits=_limits(options))
    except VerificationError as error:
        raise LanguageError(error.code, "The selected native profile cannot establish this predictor. "
                            "Retain the open obligation or implement the missing compiler operation", block.span) from error
    evidence = result["evidence"]
    execution = evidence["execution"]
    require(forecast["binding"] == "result" and forecast["outcome"] == execution["status"] == "SUCCESS"
            and result["verification"]["kernel_checked"] is True
            and evidence["source_sha256"] == forecast["source_sha256"] == raw_digest(pair[0])
            and evidence["compilation_identity"] == forecast["compiled_identity"] == pair[1]["identity"]
            and evidence["module_lock_sha256"] == digest(forecast["lock"])
            and (adoption is None or adoption["prediction_lock"] == evidence["module_lock_sha256"])
            and evidence["input_request_bytes_sha256"] == raw_digest(request)
            and canonical(evidence["inputs"]) == request
            and canonical(execution["value"]) == canonical(forecast["value"])
            and execution["steps"] == forecast["steps"] and evidence["limits"] == forecast["limits"],
            "The kernel result differs from the issued predictor, selected sources or typed request", block)
    from ..research_record import note_result
    note_result(result, "native-prediction")
    original_pins = dict(sorted(originals.items()))
    decoding = (dict(csv_sha256=original_pins, csv_decoding="host_premise")
                if all(key.endswith(".csv") for key in originals)
                else dict(original_sha256=original_pins, original_decoding="host_premise"))
    return dict(status="KERNEL_CHECKED", evidence=digest(evidence), profile=evidence["profile"],
                scope="prediction result from the typed input request",
                predictor_span=[0, len(pair[0])], predictor_sha256=evidence["source_sha256"],
                plan_sha256=adoption["plan_sha256"] if adoption else None,
                prediction_lock=evidence["module_lock_sha256"], result_sha256=digest(execution["value"]),
                input_request_sha256=raw_digest(request), physical_validation=False, **decoding)


def _guard(module, name, inputs, opts, dependencies):
    decl = next(n for n in module.declarations if n.kind == "let" and n["name"] == name)
    prefix = module.source[:decl.span.end]
    program = compile_source(prefix, dependencies)
    trace = GuardTrace()
    item = _guard_receipt(prefix, program, inputs, name, _limits(opts), dependencies, trace)
    if item["outcome"] != "SUCCESS":
        raise _execution_failure(item)
    if item["value"]["value"] is True:
        return item, None
    return item, trace.refusal(name, module.source, prefix, dependencies, program["lock"]["symbols"])


def _issue_base(module, spec):
    base = _base(module, REVIEW)
    if "authored_source_sha256" in spec:
        base.update(authored_source_sha256=spec["authored_source_sha256"], model_source_sha256=module.source_sha256)
    if "proposal_control" in spec:
        control = spec["proposal_control"]
        base.update(source_sha256=control["authored_source_sha256"],
                    authored_source_sha256=control["authored_source_sha256"],
                    model_source_sha256=control["model_source_sha256"])
    return base


def compute(module, study, asset, *, issue_only, issued, proof_backend, dependencies=(), authored_source=None,
            adopted_plan=None, adopted_plan_sha256=None, receipt=None, authored_digest=None):
    dependencies = selected_sources(module, dependencies)
    lowered = lower_study(module, study, dependencies=dependencies, authored_source=authored_source)
    spec, predictor, evaluator, props, stages = lowered.staged()
    if authored_digest is not None:
        if authored_source is not None:
            require(raw_digest(authored_source) == authored_digest, "Authored source identity changed", study)
        else:
            require(isinstance(authored_digest, str) and authored_digest.startswith("sha256:")
                    and len(authored_digest) == 71 and all(c in "0123456789abcdef" for c in authored_digest[7:]),
                    "Supply an authored source SHA-256", study)
            spec["authored_source_sha256"] = authored_digest
    adoption, prediction_lock = _adopt_plan(authored_source or module.source, study, dependencies,
                                          adopted_plan, adopted_plan_sha256)
    if adoption is not None:
        spec["adoption"] = adoption
    require(not dependencies or proof_backend is None or adoption is not None,
            "Supply the approved plan and SHA-256 before native prediction with equation modules", study)
    require(proof_backend is not None or spec["options"]["proof"] != "native",
            "Choose an installed Lean backend for the requested native proof", study)
    require(issue_only or type(issued) is dict, "Select the complete prediction before assessment", study)
    # A loaded study adapter may differ from edited files on disk even
    # when the top-level language compiler has not changed.
    identity = _issue_base(module, spec)
    for is_issue, prior in ((False, receipt), (True, None if issue_only else issued)):
        if prior is None:
            continue
        recorded = prior.get("specification") if type(prior) is dict else None
        require(type(recorded) is dict, "Supply a complete retained study specification", study)
        read_contract(recorded, edition=CURRENT)
        require(prior.get("checker") == identity["checker"] and canonical(recorded) == canonical(spec),
                "Restore the exact original study, adopted plan and module versions before reading data", study)
        expected = {**identity, "profile": PROFILE, "command": "study", "authority": "exposed-development-only"}
        if is_issue or issue_only:
            stages_allowed = {"prediction_only"}
            if is_issue and "checkpoints" in spec:
                stages_allowed.add("checkpoint")
            if "series" in spec or spec.get("cohort", {}).get("enabled"):
                stages_allowed.add("incomplete_prediction")
            if (type(prior.get("issuance")) is not str or prior["issuance"] not in stages_allowed
                    or prior.get("status") != "INCONCLUSIVE"):
                raise LanguageError("STUDY_CONTRACT" if is_issue else "STUDY_REPLAY_MISMATCH",
                                    "Supply the original issue for this phase. An assessment cannot serve "
                                    "as the prediction that preceded it.", study.span)
        if (any(type(prior.get(k)) is not type(v) or prior.get(k) != v for k, v in expected.items())
                or any(prior.get(k, False) is not False for k in
                       ("eligible_for_training", "promotion_authorized", "independent_improvement"))):
            raise LanguageError("STUDY_CONTRACT" if is_issue else "STUDY_REPLAY_MISMATCH",
                                "Restore the original issue, source, registry, module and proof scope. "
                                "Inspect an earlier edition separately before issuing from revised source.", study.span)
    if "series" in spec:
        from . import unit_series
        return unit_series.compute(module, study, asset, props, spec, predictor, evaluator, stages,
                                   dependencies=dependencies, issue_only=issue_only, issued=issued,
                                   proof_backend=proof_backend, prediction_lock=prediction_lock, adoption=adoption)
    opts = spec["options"]
    inputs, pins = {}, {}
    def bind(group, selection=None):
        from .checkpoints import binding_order

        for name in binding_order(spec[group], selection):
            table = spec[group][name]
            raw = asset(table["file"], props[group])
            pin = raw_digest(raw)
            require(pin not in pins.values(), "Duplicate input material across study roles", props[group])
            inputs[name] = decode_table(raw, table, props[group])
            pins[table["file"]] = pin
    bind("inputs")
    admission, refusal = _guard(module, "admissible", inputs, opts, dependencies)
    if refusal is not None:
        error = LanguageError("STUDY_CONTRACT", "The original failed the authored predictor domain. "
                              + describe_refusal(refusal), Span(**refusal["span"]))
        error.source_sha256 = refusal["source_sha256"]
        error.guard = refusal
        raise error
    if spec.get("cohort", {}).get("enabled"):
        from . import cohort
        return cohort.compute(module, study, asset, props, spec, stages, inputs, pins, bind, admission,
                              dependencies=dependencies, issue_only=issue_only, issued=issued,
                              proof_backend=proof_backend, prediction_lock=prediction_lock, adoption=adoption)
    forecasts = _execute(predictor, inputs, ISSUE, opts, dependencies)
    require(forecasts["admissible"]["value"] == admission["value"], "Predictor guard changed", study)
    proof = _certificate(predictor, inputs, proof_backend, study, opts, dependencies, prediction_lock,
                         forecast=forecasts["result"], originals=pins, adoption=adoption)
    base = {**identity, "profile": PROFILE, "status": "INCONCLUSIVE", "use": spec["charter"]["decision"],
            "specification": spec, "admission": admission, "forecast": forecasts, "assets": dict(sorted(pins.items())),
            "proof": proof, "command": "study", "issuance": "prediction_only",
            "source_lines": {study["name"]: study.span.line}, "authority": "exposed-development-only"}
    if issue_only:
        return base
    frozen = ()
    if "checkpoints" in spec:
        from . import checkpoints
        interim = checkpoints.advance(module, study, base, issued, stages, bind, inputs, pins, dependencies)
        if interim is not None:
            return interim
        base = issued
        frozen = tuple(row["binding"] for row in base["checkpoints"])
    else:
        require(encoded(base) == encoded(issued),
                "Match the entire original prediction before reading exposed measurements", study)
    bind("observations", spec.get("final_observations"))
    common_support, refusal = _guard(module, "comparable", inputs, opts, dependencies)
    if refusal is not None:
        return {**base, **contrast.incomparable("Independent observation support differs"),
                "issued_sha256": raw_digest(encoded(base)),
                "refusal": refusal, "assessment": {"comparable": common_support}, "assets": dict(sorted(pins.items())),
                "proposal": None, "independent_improvement": False, "eligible_for_training": False,
                "promotion_authorized": False}
    # The complete source is compiled independently. Verify the identical predictor values again.
    extra = contrast.extra(spec)
    checks = _execute(evaluator, inputs, ISSUE+ASSESS+extra+frozen, opts, dependencies)
    for row in base.get("checkpoints", ()):
        require(encoded(checks[row["binding"]]["value"]) == encoded(row["value"]),
                "Assessment changed a committed intermediate prediction", study)
    require(all(checks[key]["value"] == forecasts[key]["value"] for key in ISSUE),
            "The assessment changed a prediction or control", study)
    common = checks["comparable"]["value"]["value"]
    require(common is True, "Assessment guard changed", study)
    return {**base, **contrast.conclusion(spec, checks, study), "issuance": "exposed_assessment",
            "issued_sha256": raw_digest(encoded(base)),
            "assessment": checks, "assets": dict(sorted(pins.items())),
            "proposal": checks["revision"]["value"] if common else None,
            "eligible_for_training": False, "independent_improvement": False, "promotion_authorized": False}


def describe(report, unit=None):
    yield "Decision  "+report["use"]
    yield from contrast.describe(report)
    if "series" in report["specification"]:
        from . import unit_series
        yield from unit_series.describe(report, unit)
        return
    if "blocks" in report:
        from . import cohort
        yield from cohort.describe(report)
        yield "Development only. Independent confirmation remains open."
        return
    focused = "focus" in report["specification"] and unit is not None
    if focused:
        yield "Selected values from the full receipt"
        yield from evidence_focus.describe(report, unit)
    else:
        yield "Prediction  "+str(report["forecast"]["result"]["value"])
        yield "Control  "+str(report["forecast"]["baseline"]["value"])
    yield "Proof  "+report["proof"]["status"]+" · "+report["proof"]["scope"]
    for row in report.get("checkpoints", ()):
        yield "Frozen "+row["binding"]+"  "+str(row["value"])
    if report.get("issuance") == "checkpoint":
        yield "Save this checkpoint and pass it to --issued before the next reveal."
    elif report.get("issuance") == "incomparable":
        if "refusal" in report:
            yield describe_refusal(report["refusal"])
        yield "Support differs. No effect, score or proposed change."
    elif "assessment" in report:
        if not focused:
            yield "Effect  "+str(report["assessment"]["effect"]["value"])
        proposal = report["proposal"]
        if focused and proposal.get("kind") == "string":
            proposal = encoded(proposal["value"]).decode()
        yield "Proposed revision  "+str(proposal)
    yield "Development only. Independent confirmation remains open."
