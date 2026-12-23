"""Run one study against declared originals or a complete set of embedded inputs."""
from fractions import Fraction as Q

from ..ast import LanguageError
from ..physical_source import _text
from . import REVIEW, _base, _source, check_study, encoded, predict_study
from .balance import require
from .experiment import PROFILE
from . import profile_registry as registry
from . import enclosed, inverse, inverse_family, portable, workflow, moving, stage_archive, stratigraphic_history
from . import adjacent, documentary, forecast as campaign, survey_design, diagnosis, evidence_program, source_plan
from scicert.core.codec import raw_digest


def _valid_path(key, field):
    if field and isinstance(key, str):
        if key.endswith(".csv.gz"):
            return portable.valid_path(key[:-3])
        if key.endswith(".npz"):
            return portable.valid_path(key[:-4] + ".csv")
    return portable.valid_path(key)


def _module_originals(dependencies, archive_dependencies):
    """Accept either historical spelling without merging two different closures."""
    if dependencies is None:
        return () if archive_dependencies is None else adjacent.module_sources(archive_dependencies)
    originals = adjacent.module_sources(dependencies)
    if archive_dependencies is not None and archive_dependencies is not dependencies:
        require(originals == adjacent.module_sources(archive_dependencies),
                "Supply one consistent set of original study modules")
    return originals


def _uses_study_libraries(root):
    return evidence_program.selected(root) is not None or any(
        node.kind == "scientific" and node["category"] == "study"
        and any(m.kind == "property" and m["name"] == "assurance"
                and m["value"].get("value") == documentary.PROFILE for m in node["members"])
        for node in root.declarations)


def _investigation(root):
    return any(n.get("category") == "investigation" for n in root.declarations)


def _selection(root):
    """Identify a study without decoding embedded inputs or resolving imported originals."""
    from ..scientific_study_graph import selected_study

    if _investigation(root):
        return registry.INVESTIGATION, next(n for n in root.declarations if n.get("category") == "investigation")
    blocks = [n for n in root.declarations if n.kind == "scientific" and n["category"] == "study"]
    require(len(blocks) == 1, "Declare exactly one study")
    study = blocks[0]
    assurances = [m["value"] for m in study["members"] if m.kind == "property" and m["name"] == "assurance"]
    require(len(assurances) == 1, "Name the study assurance profile", study)
    if selected_study(root) is not None:
        return registry.GRAPH, study
    last = root.declarations[-1]
    if last.get("category") == "dataset" and last["name"] == portable.NAME:
        last = root.declarations[-2]
    if last.get("category") == "dataset" and last["name"] == "study_inputs":
        registry.admit_method(_source(root.source[:last.span.start]), last)
        return registry.REGISTERED, study
    profile = _text(assurances[0])
    require(profile not in (registry.INVESTIGATION, registry.REGISTERED),
            "Use an investigation declaration or a registered method with its study_inputs dataset", study)
    return profile, study


def _preflight(root, **controls):
    profile, node = _selection(root)
    embedded = any(n.get("category") == "dataset" and n["name"] == portable.NAME for n in root.declarations)
    spec = registry.admit(profile, node, embedded=embedded, **controls)
    if spec.adoption and not controls.get("plan") and not controls.get("proposal"):
        imported = any(n.kind == "import" for n in root.declarations)
        adopted = controls.get("adopted_plan") is not None
        native = any(m.kind == "property" and m["name"] == "proof" and m["value"].get("value") == "native"
                     for m in node["members"])
        require(not native or controls.get("proof_backend") is not None,
                "Choose an installed Lean backend for the requested native proof", node)
        require(not adopted or imported,
                "Select the saved evidence plan with its approved digest and original equation modules", node)
        require(not imported or controls.get("proof_backend") is None or adopted,
                "Supply the approved plan and SHA-256 before native prediction with equation modules", node)
    return profile, spec


def preflight_study(source, *, plan=False, original=None, develop=None, proposal=False, receipt=None,
                    issue_only=False, issued=None, journal=None, proof_backend=None, archive_root=None,
                    adopted_plan=None, adopted_plan_sha256=None, modules=False, locks=False, data_root=None):
    """Select a route from source bytes and option presence before opening any additional files."""
    root = _source(source)
    if not any(n.get("category") in ("study", "investigation") for n in root.declarations):
        if (sum((plan, original is not None, develop is not None, proposal)) != 1 or modules or locks
                or issued is not None or journal is not None or archive_root is not None or data_root is not None
                or adopted_plan is not None or adopted_plan_sha256 is not None
                or type(issue_only) is not bool or issue_only != (original is not None)
                or (proof_backend is not None and original is None)
                or (receipt is not None and (develop is not None or proposal))):
            raise LanguageError("STUDY_PHASE", "Use a compatible standalone calculation, plan or development mode")
        return "exact-computation/1"
    if develop is not None or original is not None:
        raise LanguageError("STUDY_PHASE", "Use standalone typed source for development or data-only prediction")
    profile, _ = _preflight(root, plan=plan, proposal=proposal, receipt=receipt, issue_only=issue_only,
                            issued=issued, journal=journal, proof_backend=proof_backend, archive_root=archive_root,
                            adopted_plan=adopted_plan, adopted_plan_sha256=adopted_plan_sha256,
                            modules=modules, locks=locks, data_root=data_root)
    return profile


def execute_program(source, asset, *, dependencies=None, receipt=None, proof_backend=None, issue_only=False,
                    adopted_plan=None, adopted_plan_sha256=None,
                    issued=None, journal=None, field_asset=None, archive_custody=None, archive_dependencies=None,
                    score_archive_validation=None, score_archive_custody=None,
                    geometry_dataset=None, geometry_custody=None, mesh_transfer_custody=None,
                    scientific_lineage=None, guard_diagnostic_originals=None, causal_custody=None,
                    shape_custody=None, layered_shape_custody=None, regional_inverse_custody=None,
                    compartment_custody=None, retrospective_compartment_custody=None, record_review=None):
    """Build and check a single source and all its explicitly named data dependencies."""
    scientific = any(item is not None for item in (
        archive_custody, score_archive_validation, score_archive_custody, geometry_dataset, geometry_custody,
        mesh_transfer_custody, scientific_lineage, guard_diagnostic_originals, causal_custody, shape_custody,
        layered_shape_custody, regional_inverse_custody, compartment_custody, retrospective_compartment_custody,
        record_review))
    controls = dict(issue_only=issue_only, issued=issued, journal=journal, receipt=receipt,
                    proof_backend=proof_backend, adopted_plan=adopted_plan, adopted_plan_sha256=adopted_plan_sha256,
                    scientific=scientific)
    if record_review is not None:
        require(type(record_review) is dict and set(record_review) <= {"validation", "custody", "reviewer", "endorsement"}
                and all(x is None for x in (scientific_lineage, guard_diagnostic_originals, shape_custody,
                                            causal_custody, layered_shape_custody, regional_inverse_custody, compartment_custody,
                                            retrospective_compartment_custody, archive_custody, score_archive_validation,
                                            score_archive_custody, geometry_dataset, geometry_custody,
                                            mesh_transfer_custody)),
                "Keep read-only report review separate from scientific execution and scoring")
    if scientific_lineage is not None:
        # Do not advance custody or open a scientific run for a planning-only
        # request. Leave invalid originals to the normal failure recorder.
        try:
            original = _source(source)
        except LanguageError:
            pass
        else:
            if any(n.get("category") in ("study", "investigation") for n in original.declarations):
                _preflight(original, **controls)
        archive_dependencies = _module_originals(dependencies, archive_dependencies)
        require(adopted_plan is None and adopted_plan_sha256 is None,
                "Study plan adoption cannot authorize scientific graph custody")
        require(guard_diagnostic_originals is None, "Standalone guard diagnostics cannot enter a recorded scientific run")
        require(retrospective_compartment_custody is None,
                "Prepared historical production records exact custody separately")
        from ..scientific_run_lineage import record_study

        def run(custodies):
            return execute_program(source, asset, receipt=receipt, proof_backend=proof_backend, issue_only=issue_only,
                                   issued=issued, journal=journal, field_asset=field_asset,
                                   archive_custody=custodies["archive"], archive_dependencies=archive_dependencies,
                                   score_archive_validation=score_archive_validation, score_archive_custody=custodies["score"],
                                   geometry_dataset=geometry_dataset, geometry_custody=custodies["geometry"],
                                   mesh_transfer_custody=custodies["mesh"], causal_custody=custodies["causal"],
                                   shape_custody=custodies["shape"], layered_shape_custody=custodies["layered_shape"],
                                   regional_inverse_custody=custodies["regional_inverse"],
                                   compartment_custody=custodies["compartment"])

        return record_study(source, archive_dependencies, scientific_lineage, operation=run,
                            custodies={"archive": archive_custody, "score": score_archive_custody,
                                       "geometry": geometry_custody, "mesh": mesh_transfer_custody, "causal": causal_custody,
                                       "shape": shape_custody, "layered_shape": layered_shape_custody,
                                       "regional_inverse": regional_inverse_custody, "compartment": compartment_custody})
    from ..research_record import note_originals, note_origin

    # Select one role for every original. Keep graph and evidence inputs
    # separate even when a caller uses the earlier keyword for both.
    equations = originals = ()
    try:
        outer = _source(source)
        profile, spec = _preflight(outer, **controls)
        originals = _module_originals(dependencies, archive_dependencies)
        require(not originals or spec.modules,
                "Only evidence, documentary and scientific graph studies accept original modules")
        archive_dependencies = originals
        if not _investigation(outer) and _uses_study_libraries(outer):
            equations = evidence_program.selected_sources(outer, originals)
            archive_dependencies = ()
    finally:
        note_originals(source, equations or originals)
    file_digest = outer.source_sha256
    if profile == registry.INVESTIGATION:
        from ..scheduler import schedule_investigation

        plan = schedule_investigation(outer.source, dependencies=archive_dependencies)
        return {**plan, "profile": profile, "module": outer.name,
                "source_sha256": file_digest, "source_lines": outer.source.decode("utf-8").splitlines(),
                "kernel_proof_established": False, "empirical_qualification_established": False}
    module, embedded = portable.unpack(outer)
    original_source = module.source
    from ..scientific_proposals import study_model_source

    model_source = study_model_source(original_source, root=module)
    if model_source != original_source:
        module = _source(model_source)
        note_origin("scientific-model-prefix", model_source, slot="study-model")
    external = asset
    seen = {}
    remaining = spec.total_limit

    def asset(key, block):
        nonlocal remaining
        if not _valid_path(key, profile == campaign.PROFILE):
            raise LanguageError("STUDY_ASSET", "Use a safe relative study data path", block.span)
        cap = spec.asset_limit
        if (profile == evidence_program.PROFILE and key.endswith(".json")
                and any(m.get("name") == "series" for m in study["members"])):
            # The bounded series container has its own per-unit limits.
            require("/" not in key, "Use a series beside the program", block)
        elif not spec.field and profile not in {workflow.PROFILE, registry.REGISTERED}:
            require("/" not in key, "Use a simple filename beside the program", block)
            cap = 65536 if key.endswith(".csv") else 131072
        if key in seen:
            return seen[key]
        if embedded is not None:
            if key not in embedded:
                raise LanguageError("STUDY_ASSET", f"Missing packed data for {key}", block.span)
            raw = embedded[key]
        else:
            read = field_asset if spec.field and field_asset is not None else external
            raw = read(key, block)
        if (type(raw) is not bytes or len(raw) > min(remaining, cap)
                or len(seen) >= portable.COUNT_LIMIT):
            raise LanguageError("STUDY_ASSET", "Invalid or oversized study data", block.span)
        remaining -= len(raw)
        seen[key] = raw
        note_origin("asset-origin", raw, slot=key, span=block.span)
        return raw

    source = module.source
    # Resolve spans in the unpacked model. Its profile may not change.
    actual, study = _selection(module)
    require(actual == profile, "The unpacked model selected a different study profile", study)
    if adopted_plan is not None:
        require(equations, "Select the saved evidence plan with its approved digest and original equation modules",
                study)
    if guard_diagnostic_originals is not None:
        require(all(custody is None for custody in (archive_custody, score_archive_custody, geometry_custody,
                                                    mesh_transfer_custody, causal_custody, shape_custody,
                                                    layered_shape_custody, regional_inverse_custody, compartment_custody,
                                                    retrospective_compartment_custody)),
                "Standalone guard diagnostics require a separate call from scientific custody", study)
    if profile == registry.GRAPH:
        from ..compiler import compile_source
        from ..scheduler import classify_scientific_schedule
        from ..scientific_archive import execute_archive
        from ..scientific_cad import execute_geometry
        from ..scientific_mesh_transfer import execute_mesh_transfer
        from ..scientific_score_archive import execute_score_archive

        artifact = compile_source(source, archive_dependencies)
        schedule = classify_scientific_schedule(source, artifact, archive_dependencies)
        result = {**_base(module, REVIEW), "profile": profile, "status": "OPEN",
                  "graph_schedule": schedule, "method": "scientific-dependency-graph/1",
                  "use": "The graph names the methods and authorization required for scientific execution"}
        rows = {row["identity"]: row for row in artifact["scientific"]["nodes"]}
        entry = rows[artifact["scientific"]["study"]]
        prediction, = (edge["producer"] for edge in entry["reference_sites"] if edge["field"] == "prediction")
        experiment = rows[prediction]["experiment"]
        retrospective = experiment.get("retrospective_compartment")
        require(retrospective is not None or retrospective_compartment_custody is None,
                "Select the retrospective compartment profile for these prepared inputs", study)
        require(score_archive_custody is None or (score_archive_validation is not None and archive_custody is None),
                "Choose one held validation for the adopted score phase", study)
        if retrospective is not None:
            require(all(value is None for value in (
                        record_review, compartment_custody, regional_inverse_custody, archive_custody,
                        score_archive_validation, score_archive_custody, geometry_dataset, geometry_custody,
                        mesh_transfer_custody, causal_custody, shape_custody, layered_shape_custody,
                        guard_diagnostic_originals)),
                    "Run prepared historical prediction in its own forecast-only study invocation", study)
            from ..scientific_retrospective_compartment_producer import execute_retrospective_compartment

            options = {} if retrospective_compartment_custody is None else retrospective_compartment_custody
            allowed = {"prepared", "freeze", "adoption", "adopter", "warrant", "clock", "trust",
                       "max_age", "journal", "forbidden_lineage"}
            require(type(options) is dict and options.keys() <= allowed,
                    "Supply the exact prepared historical custody options", study)
            result["retrospective_compartment"] = execute_retrospective_compartment(
                source, artifact, dependencies=archive_dependencies, **options)
        for section in ("refinement", "uncertainty"):
            if section in experiment:
                result[section] = experiment[section]
        record_ids = [r["producer"] for r in entry["reference_sites"]
                      if r["field"] == "validation" and "record_scope" in rows[r["producer"]]]
        if record_ids:
            result["archival_reports"] = record_ids
        if record_review is not None:
            from ..scientific_archival_records import execute_review

            selection = dict(record_review)
            if "validation" not in selection:
                require(len(record_ids) == 1, "Choose exactly one registered archival comparison", study)
                selection["validation"] = record_ids[0]
            result["record_review"] = execute_review(source, artifact, dependencies=archive_dependencies, **selection)
            result["command"] = "study"
            result["source_lines"] = {n["name"]: n.span.line for n in module.declarations if n.kind == "scientific"}
            if receipt is not None and encoded(receipt) != encoded(result):
                raise LanguageError("STUDY_REPLAY_MISMATCH", "Archived record receipt changed", study.span)
            return result
        from ..scientific_causal_panel import selected_inference, execute_causal

        from ..scientific_shape_search import execute_shape

        causal = selected_inference(rows, prediction)
        shape = experiment.get("shape_inference")
        layered_shape = entry.get("layered_shape_inference")
        regional = experiment.get("regional_inverse")
        compartment = experiment.get("compartment")
        require((causal_custody is None or causal is not None) and (shape_custody is None or shape is not None)
                and (layered_shape_custody is None or layered_shape is not None)
                and (regional_inverse_custody is None or regional is not None)
                and (compartment_custody is None or compartment is not None),
                "Bind custody to the selected inference", study)
        require(all(custody is None for custody in (causal_custody, shape_custody,
                                                    layered_shape_custody, regional_inverse_custody, compartment_custody))
                or (score_archive_validation is None and score_archive_custody is None),
                "Separate predictive inference from the held score phase", study)
        geometries = [edge["identity"] for edge in rows[prediction]["dependencies"]
                      if "geometry" in rows[edge["identity"]].get("dataset", {})]
        if len(geometries) == 1 and geometry_dataset is None:
            geometry_dataset = geometries[0]
        if geometry_dataset is not None or geometry_custody is not None:
            require(geometry_dataset in geometries, "Select a geometry enrolled by the experiment", study)
        if shape is not None:
            result["shape_read"] = execute_shape(source, artifact, dependencies=archive_dependencies,
                                                 custody=shape_custody)
        if layered_shape is not None:
            from ..scientific_layered_shape_review import execute_layered_shape

            result["layered_shape_read"] = execute_layered_shape(source, artifact, dependencies=archive_dependencies,
                                                                 custody=layered_shape_custody)
        if regional is not None and compartment is None:
            from ..scientific_regional_inverse_review import execute_regional_inverse

            result["regional_inverse_read"] = execute_regional_inverse(
                source, artifact, custody=regional_inverse_custody, dependencies=archive_dependencies)
        if causal is not None:
            result["causal_read"] = execute_causal(source, artifact, dependencies=archive_dependencies,
                                                    custody=causal_custody)
        if guard_diagnostic_originals is not None or experiment.get("boundary_admissibility", {}).get("guard_checks"):
            from ..scientific_boundary_guard_checks import execute_guard_diagnostics

            result["boundary_guard_diagnostics"] = execute_guard_diagnostics(
                source, artifact, attachments=guard_diagnostic_originals, dependencies=archive_dependencies)
        domain_geometries = experiment.get("domain_geometries")
        if domain_geometries:
            result["domain_geometries"] = domain_geometries
        if compartment is not None:
            from ..scientific_compartment_forecast import execute_compartment

            antecedent_custody = archive_custody if compartment["opening_mode"] == "reviewed_antecedent" else None
            result["compartment_forecast"] = execute_compartment(
                source, artifact, dependencies=archive_dependencies, custody=compartment_custody,
                regional_custody=regional_inverse_custody, archive_custody=antecedent_custody)
        if (archive_custody is not None or "archive" in rows[prediction]) and (
                compartment is None or compartment["opening_mode"] != "reviewed_antecedent"):
            result["archive_read"] = execute_archive(source, artifact, custody=archive_custody,
                                                     dependencies=archive_dependencies)
        if geometry_dataset is not None or geometry_custody is not None:
            result["geometry_read"] = execute_geometry(source, artifact, experiment=prediction, dataset=geometry_dataset,
                                                       custody=geometry_custody, dependencies=archive_dependencies)
        if mesh_transfer_custody is not None or "mesh_transfer" in rows[prediction]:
            result["mesh_transfer_read"] = execute_mesh_transfer(source, artifact, custody=mesh_transfer_custody,
                                                                dependencies=archive_dependencies)
        if score_archive_validation is not None:
            report, _ = execute_score_archive(source, artifact, validation=score_archive_validation,
                                              custody=score_archive_custody, dependencies=archive_dependencies)
            result["score_archive_read"] = report
    elif profile == registry.REGISTERED:
        last = module.declarations[-1]
        from . import bindings
        from .experiment import fields

        options = {m["name"] for m in last["members"] if m.kind == "property"}
        key = "values" if "values" in options else "source"
        selection = fields(last, key + (" provider" if "provider" in options else ""))
        inputs = (encoded(workflow.literal(selection[key])) if key == "values"
                  else asset(_text(selection[key]), selection[key]))
        provider = (asset(_text(selection["provider"]), selection["provider"])
                    if "provider" in selection else None)
        scientific = _source(source[:last.span.start])
        checked = bindings.evaluate(scientific, inputs, provider)
        result = {**_base(module, REVIEW), **checked, "method": checked["profile"], "profile": profile,
                  "use": "Conditional check of the declared study inputs"}
    elif profile == stage_archive.PROFILE:
        result = {**_base(module, REVIEW), **stage_archive.evaluate(module, study, asset), "profile": profile}
    elif profile == campaign.PROFILE:
        result = {**_base(module, REVIEW), **campaign.evaluate(
            module, study, asset, issue_only=issue_only, issued=issued, journal=journal)}
    elif profile == workflow.PROFILE:
        result = {**_base(module, REVIEW), **workflow.evaluate(module, study, asset, proof_backend)}
    elif profile == PROFILE:
        forecast = predict_study(source)
        key = forecast["plan"]["data"]
        dataset = next(n for n in module.declarations if n["category"] == "dataset")
        result = check_study(source, forecast=forecast, data={key: asset(key + ".csv", dataset)})
        # The same invocation issued this forecast. Do not imply external registration.
        result["forecast_supplied"] = False
    elif profile == enclosed.PROFILE:
        from .step_proof import Trace
        trace = Trace() if proof_backend is not None else None
        result = {**_base(module, REVIEW), **enclosed.evaluate(module, asset, trace=trace)}
        if trace is not None:
            result["step_certificate"] = trace.check(proof_backend, study)
    elif profile == moving.PROFILE:
        result = {**_base(module, REVIEW), **moving.evaluate(module, asset)}
        if proof_backend is not None:
            from .step_proof import check_transport
            result["transport_certificate"] = check_transport(
                proof_backend, study, result["verification"], premises=result["proof_premises"])
    elif profile == documentary.PROFILE:
        result = documentary.review(module, study, equations, asset)
    elif profile == evidence_program.PROFILE:
        result = evidence_program.compute(module, study, asset, issue_only=issue_only, issued=issued,
                                          authored_source=original_source if model_source != original_source else None,
                                          proof_backend=proof_backend, dependencies=equations, receipt=receipt,
                                          adopted_plan=adopted_plan, adopted_plan_sha256=adopted_plan_sha256)
        from ..scientific import _unchanged_checker_build
        require(result["checker"] == _unchanged_checker_build(), "The checker changed during study execution", study)
    elif profile == diagnosis.PROFILE:
        result = {**_base(module, REVIEW), **diagnosis.evaluate(module, asset)}
    elif profile == survey_design.PROFILE:
        design = survey_design.plan(module, asset)
        base = _base(module, REVIEW)
        result = {**base, **survey_design.issue(design)}
        if issued is not None:
            from .survey_observations import update
            result.update(command="study", source_lines={study["name"]: study.span.line})
            if seen:
                result["assets"] = {k: raw_digest(data) for k, data in sorted(seen.items())}
            result = {**base, **update(design, result, issued, asset, study)}
    elif profile in {inverse_family.PROFILE, stratigraphic_history.PROFILE}:
        engine = inverse_family if profile == inverse_family.PROFILE else stratigraphic_history
        base = _base(module, REVIEW)
        result = {**base, **engine.issue(module)}
        if issued is not None:
            if profile == inverse_family.PROFILE:
                from .family_confirmation import confirm
            else:
                from .history_confirmation import confirm
            result.update(command="study", source_lines={n["name"]: n.span.line for n in module.declarations})
            result = {**base, **confirm(result, issued, asset, study)}
    elif profile == inverse.PROFILE:
        result = {**_base(module, REVIEW), **inverse.evaluate(module, asset)}
    else:
        raise LanguageError("STUDY_PROFILE", f"Missing study handler for {profile}", study.span)
    if embedded is not None:
        require(embedded.keys() == seen.keys(), "Unused embedded data", study)
        result["source_sha256"] = file_digest
        result["unpacked_source_sha256"] = raw_digest(original_source)
    if model_source != original_source and profile != evidence_program.PROFILE:
        result["authored_source_sha256"] = file_digest
        result["model_source_sha256"] = raw_digest(model_source)
    if seen:
        result["assets"] = {k: raw_digest(data) for k, data in sorted(seen.items())}
    result["command"] = "study"
    result["source_lines"] = {n["name"]: n.span.line for n in module.declarations if n.kind == "scientific"}
    if receipt is not None and encoded(receipt) != encoded(result):
        raise LanguageError("STUDY_REPLAY_MISMATCH",
                            "Study source, named assets, checker or decisions changed", study.span)
    return result


class _DataRoot:
    """Anchor the selected directory on the first authorized table read."""
    def __init__(self, folder):
        self.folder = folder
        self.fd = None

    def acquire(self):
        import os
        if self.fd is None:
            from pathlib import Path

            try:
                if isinstance(self.folder, str) and not self.folder:
                    raise ValueError
                directory = Path(self.folder)
            except (TypeError, ValueError):
                raise ValueError("Expected a directory path") from None
            self.fd = os.open(directory, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        return os.dup(self.fd)

    def close(self):
        if self.fd is not None:
            import os
            os.close(self.fd)
            self.fd = None


def _asset_reader(folder, limit=portable.ASSET_LIMIT):
    import os
    import stat

    def read(name, block):
        if not _valid_path(name, limit == campaign.MAX_FIELD_FILE):
            raise LanguageError("STUDY_ASSET", "Use a safe relative study data path", block.span)
        try:
            # Open each descendant relative to its verified parent. A file swap
            # cannot redirect subsequent reads through a symbolic link.
            parts = name.split("/")
            fd = (folder.acquire() if isinstance(folder, _DataRoot)
                  else os.open(folder, os.O_RDONLY | os.O_DIRECTORY))
            try:
                for part in parts[:-1]:
                    child = os.open(part, os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY, dir_fd=fd)
                    os.close(fd)
                    fd = child
                with os.fdopen(os.open(parts[-1], os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK,
                                       dir_fd=fd), "rb") as stream:
                    if not stat.S_ISREG(os.fstat(stream.fileno()).st_mode):
                        raise ValueError("Expected an ordinary data file")
                    return stream.read(limit + 1)
            finally:
                os.close(fd)
        except (OSError, ValueError) as exc:
            if isinstance(folder, _DataRoot):
                raise LanguageError("STUDY_ASSET", f"Cannot read {name} in the selected data root. "
                                    "Check the directory, file type and access for this stage.", block.span) from exc
            raise LanguageError("STUDY_ASSET", f"Cannot read {name} as a regular file", block.span) from exc

    return read


def _read_source(path):
    try:
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"Expected a regular file named {path.name}")
        with path.open("rb") as stream:
            data = stream.read(portable.SOURCE_LIMIT + 1)
        if len(data) > portable.SOURCE_LIMIT:
            raise ValueError("Study exceeds 1 MB")
        return data
    except (OSError, ValueError) as exc:
        raise LanguageError("STUDY_SOURCE", str(exc)) from exc


def pack_file(path):
    """Check, package and reproduce the full study in memory before publication."""
    source = _read_source(path)
    outer = _source(source)
    _, spec = _preflight(outer)
    _, existing = portable.unpack(outer)
    require(existing is None, "This study already has embedded data")
    reader, assets = _asset_reader(path.parent), {}

    def capture(name, block):
        # Source-only studies can round-trip unchanged. Never read an
        # external-only original in order to discover that packing is barred.
        require(spec.package, "Keep external evidence outside this study", block)
        assets[name] = reader(name, block)
        return assets[name]

    def no_files(name, block):
        raise LanguageError("STUDY_ASSET", f"Missing original data for {name}", block.span)

    original = execute_program(source, capture)
    bundle = portable.package(source, assets)
    replay = execute_program(bundle, no_files)
    for field in ("source_sha256", "unpacked_source_sha256"):
        original.pop(field, None)
        replay.pop(field, None)
    require(encoded(original) == encoded(replay), "Embedded data changed a study result")
    return bundle


def run_file(path, *, dependencies=None, receipt=None, proof_backend=None, issue_only=False, issued=None, journal=None,
             data_root=None,
             adopted_plan=None, adopted_plan_sha256=None,
             archive_root=None, archive_custody=None, archive_dependencies=None, score_archive_validation=None,
             score_archive_custody=None, geometry_dataset=None, geometry_custody=None, mesh_transfer_custody=None,
             scientific_lineage=None, guard_diagnostic_originals=None, causal_custody=None,
             shape_custody=None, layered_shape_custody=None, regional_inverse_custody=None,
             compartment_custody=None, retrospective_compartment_custody=None, record_review=None):
    directory = _DataRoot(data_root) if data_root is not None else None
    local = _asset_reader(path.parent, campaign.MAX_FIELD_FILE)
    archive = _asset_reader(archive_root, campaign.MAX_FIELD_FILE) if archive_root is not None else None

    def field(name, block):
        if archive and name.startswith("archive/"):
            return archive(name.removeprefix("archive/"), block)
        return local(name, block)

    try:
        source = _read_source(path)
        if directory is not None or archive_root is not None:
            preflight_study(source, archive_root=archive_root, data_root=data_root, proof_backend=proof_backend,
                            issue_only=issue_only, issued=issued, journal=journal, receipt=receipt,
                            adopted_plan=adopted_plan, adopted_plan_sha256=adopted_plan_sha256)

        def modules():
            # Delay adjacent library discovery until the in-memory gate
            # has checked every requested operation, including host custody.
            originals = _module_originals(dependencies, archive_dependencies)
            if scientific_lineage is None and b"libraries" in source and not _investigation(_source(source)):
                originals = adjacent.originals(path, source, originals)
            yield from originals

        assets = _asset_reader(path.parent if directory is None else directory)
        return execute_program(source, assets, receipt=receipt,
                               adopted_plan=adopted_plan, adopted_plan_sha256=adopted_plan_sha256,
                               proof_backend=proof_backend, issue_only=issue_only, issued=issued, journal=journal,
                               field_asset=field, archive_custody=archive_custody,
                               archive_dependencies=modules(), score_archive_validation=score_archive_validation,
                               score_archive_custody=score_archive_custody, geometry_dataset=geometry_dataset,
                               geometry_custody=geometry_custody, mesh_transfer_custody=mesh_transfer_custody,
                               scientific_lineage=scientific_lineage, guard_diagnostic_originals=guard_diagnostic_originals,
                               causal_custody=causal_custody, shape_custody=shape_custody,
                               layered_shape_custody=layered_shape_custody, regional_inverse_custody=regional_inverse_custody,
                               compartment_custody=compartment_custody,
                               retrospective_compartment_custody=retrospective_compartment_custody,
                               record_review=record_review)
    except LanguageError:
        raise
    except (ArithmeticError, ValueError, KeyError, TypeError, RecursionError) as error:
        raise LanguageError("STUDY_CONTRACT", str(error)) from error
    finally:
        if directory is not None:
            directory.close()


def display(result, name):
    """Render source locations and decision causes. The exact receipt is authoritative."""
    from decimal import Decimal, localcontext

    if result.get("format") == "scicert-native-development-result/1":
        return (f'{result["status"]}  {name}\nSelection  {result["selection"]}\nHistory  {result["history"]}'
                f'\nProposal calls  {result.get("proposal_calls", 0)}. Independent improvement remains open.')
    if result.get("profile") == "scicert-typed-study-prediction/1":
        return (f'Conditional prediction  {name}\nOriginal  {result["original"]}\n'
                f'{result["forecast"]["result"]["value"]}\nProof  {result["proof"]["status"]}')

    def fmt(value):
        x = Q(value)
        with localcontext() as context:
            context.prec = 8
            return str(Decimal(x.numerator) / Decimal(x.denominator))

    def unit(dim):
        from ..types import unit_info
        for symbol in ("W", "N", "Pa", "J", "m", "kg", "s", "mol", "m^3", "m^3/s", "kg/m^3", "K"):
            if tuple(dim) == unit_info(symbol)[0]:
                return symbol
        return " ".join(a if b == 1 else f"{a}^{b}" for a, b in
                        zip(("m", "kg", "s", "A", "K", "mol", "cd"), dim) if b) or "1"

    lines = [f'{result["status"]}  {name}  ({result["module"]})']
    if result["profile"] == "scicert-scientific-investigation/1":
        from ..error_budgets import describe as describe_budget
        for budget in result["graph"].get("error_budgets", ()):
            lines.extend("  " + line for line in describe_budget(budget))
        for node in result["graph"]["nodes"]:
            lines.append(f'  line {node["span"]["line"]}: {node["name"]} ({node["operation"]})')
        lines.append("  Plan only. No inputs opened or decision established.")
        for row in result["graph"]["nodes"]:
            if row["operation"] == "simulate":
                route = "simulate --binding" if row["fields"]["mode"] == "scenario" else "host prediction API"
                lines.append(f'  Separate execution via {route} {row["name"]}')
        return "\n".join(lines)
    loc = result["source_lines"]
    if result["profile"] == source_plan.PROFILE:
        lines.extend(source_plan.describe(result))
    elif result["profile"] == documentary.PROFILE:
        lines.extend((result["contract"]["question"], result["contract"]["scope"],
                      "Read-only archive review. No prediction or approval.", str(result["review"]["value"])))
    elif result["profile"] == evidence_program.PROFILE:
        lines.extend(evidence_program.describe(result, unit))
    elif result["profile"] == diagnosis.PROFILE:
        lines.extend(diagnosis.describe(result))
    elif result["profile"] == survey_design.PROFILE:
        lines.extend(survey_design.describe(result))
    elif result["profile"] == stratigraphic_history.PROFILE:
        lines.extend(stratigraphic_history.describe(result))
    elif result["profile"] == inverse_family.PROFILE:
        lines.extend(inverse_family.describe(result))
    elif result["profile"] == "registered-method/v1":
        lines.append(f'  {result["method"]}  {result["scope"]}')
        for key, row in result["claims"].items():
            lines.append(f'  {row["decision"]}  {name}:{loc[key]}  {key}')
    elif "graph_schedule" in result:
        if "record_review" in result:
            view = result["record_review"]
            lines.append(f'  Archived reports  {view["status"]}')
            for key, row in view.get("reports", {}).items():
                lines.append(f'  {key}  {row["reported"]["assistance_scope"]}  autonomy unresolved')
        if "shape_read" in result:
            report = result["shape_read"]
            lines.append(f'  Layer alternatives  {report["status"]}')
            if "feasible" in report:
                pairs = report["comparisons"]
                count = sum(bool(pair["separating_probes"]) for pair in pairs)
                lines.append(f'  Compatible  {len(report["feasible"])} of {report["plan"]["candidates"]}')
                lines.append(f'  Pairs with a separating proposed reading  {count} of {len(pairs)}')
                lines.append("  Conditional on the finite choices and stated response errors.")
        if "layered_shape_read" in result:
            report = result["layered_shape_read"]
            pairs = [pair for pair in report["comparisons"] if pair["both_retained"]]
            distinguished = sum(any(probe["status"] == "DISTINGUISHES_ON_DECLARED_ERROR"
                                    for probe in pair["discriminators"].values()) for pair in pairs)
            lines.append(f'  Static layer alternatives  {report["status"]}')
            lines.append(f'  Retained  {len(report["retained"])} of {len(report["alternatives"])}')
            lines.append(f'  Retained pairs with a separating proposed reading  {distinguished} of {len(pairs)}')
        if "compartment_forecast" in result:
            lines.append(f'  Compartment forecast  {result["compartment_forecast"]["status"]}')
        if "regional_inverse_read" in result:
            lines.append(f'  Regional inference  {result["regional_inverse_read"]["status"]}')
        typed = result["graph_schedule"]
        lines.append(f'  {len(typed["nodes"])} declarations across {len(typed["waves"])} dependency waves')
        for row in typed["nodes"]:
            if row["dispatch"] == "OPEN_AUTHORITY":
                lines.append(f'  {row["dispatch"]}  {name}:{loc[row["name"]]}  {row["name"]}')
    elif result["profile"] == stage_archive.PROFILE:
        lines.append("  Retrospective stage comparison. No prospective or delivery evidence.")
        for key in ("all", "event"):
            if key in result["summary"]:
                row = result["summary"][key]
                c = row["counts"]
                lines.append(f'  {key}  {c["submitted"]}/{c["scheduled"]} issues, '
                             f'{c.get("paired", 0)}/{c["targets"]} matched stage targets')
                lines.append(f'  Trend minus candidate mean absolute error (m)  {row["paired_gain_over_trend1_m"]}')
    elif result["profile"] == campaign.PROFILE:
        lines.extend(campaign.describe(result, name, fmt))
    elif result["profile"] == workflow.PROFILE:
        lines.extend(workflow.describe(result, name, fmt))
    elif result["profile"] == PROFILE:
        forecast = result["forecast"]
        plan = forecast["plan"]
        lines.append(plan["use"])
        for label, proof in forecast["balances"].items():
            if proof["preserved"]:
                lines.append(f'  PASS  {label} conserved')
            else:
                lines.append(f'  FAIL  {name}:{loc[plan["model"]]}  {label}  initial residual '
                             f'{proof["initial_residual"]}, drift {proof["drift"]}, slopes {proof["coefficients"]}')
        for row in forecast["trials"]:
            lines.append(f'  {row["steps"]} steps   error bound ≈ {fmt(row["max_error_upper_si"])} '
                         f'{unit(plan["dimension"])}   budget {fmt(plan["error_budget_si"])}')
        hit = forecast.get("first_passage")
        if hit:
            limits = " to ".join(map(fmt, hit.get("interval_s", [])))
            lines.append(f'  First passage  {hit["status"]}' + (f'  {limits} s' if limits else ''))
        for claim, outcome in result["claims"].items():
            lines.append(f'  {outcome["decision"]}  {name}:{loc[claim]}  {claim}')
            for row in outcome.get("rows", []):
                if row["discrepancy_si"] is None:
                    lines.append("    " + row["reason"])
                else:
                    lo, hi = map(fmt, row["discrepancy_si"])
                    units = "s" if hit else unit(plan["dimension"])
                    lines.append(f'    {row["decision"]} at {fmt(row["time_s"])} s  '
                                 f'discrepancy [{lo}, {hi}] vs {fmt(plan["tolerance_si"])} {units}')
        if forecast["status"] == "ERROR_BUDGET_UNRESOLVED":
            lines.append("  Comparison blocked. Inspect the error budget, time bracket and refinement limit.")
    else:
        lines.append(result["use"])
        if result["profile"] == enclosed.PROFILE:
            lines.extend(enclosed.describe(result, name, fmt, unit))
        elif result["profile"] == moving.PROFILE:
            lines.extend(moving.describe(result, name, fmt, unit))
        rows = result.get("hypotheses", [])
        if rows:
            lines.append(f'  {result["feasible"]} of {len(rows)} hypotheses survive physical and fit constraints')
            for i, row in enumerate(rows):
                if row["feasible"] and sum(r["feasible"] for r in rows[:i]) < 6:
                    values = ", ".join(f'{k}={fmt(v["value"])}' + (" " + unit(v["dimension"]) if "dimension" in v else "")
                                       for k, v in row["inputs"].items())
                    lines.append(f'    [{i}] {values or "fixed inputs"}')
            if not result["feasible"]:
                for key, obs in result["observations"].items():
                    if obs["role"] == "fit":
                        count = sum(Q(row["fit_excess_si"][key]) > 0 for row in rows)
                        lines.append(f'  {name}:{obs["line"]}  {key} rules out {count} hypotheses')
                lines.append(f'  Physical constraints rule out {sum(not r["admissible"] for r in rows)} hypotheses')
                lines.append("  Confirmation blocked. Inspect the grid, equations and fit measurements.")
            if result["optimization"]:
                choice = result["optimization"]
                lines.append(f'  Minimum among fit survivors  {choice["target"]} = {fmt(choice["minimum_si"])} '
                             f'{unit(choice["dimension"])} at {choice["minimizers"]}')
            if result["feasible"] > 1:
                lines.append("  Multiple hypotheses remain. Every requirement covers all survivors.")
        for claim, outcome in result["claims"].items():
            from ..types import unit_info
            units = outcome["unit"] or unit(outcome["dimension"])
            scale = unit_info(units)[1] if outcome["unit"] else Q(1)
            def shown(value):
                return fmt(Q(value) / scale)
            sensor = result["observations"][outcome["observation"]]
            lines.append(f'  {outcome["decision"]}  {name}:{loc[claim]}  {claim}  '
                         f'{outcome["condition"]} {shown(outcome["limit_si"])} {units}')
            lines.append(f'    {outcome["observation"]} at line {sensor["line"]}  '
                         f'{shown(sensor["value"])} ± {shown(sensor["radius"])} {units}  '
                         f'calibration line {sensor["calibration_line"]}')
            interval = outcome.get("prediction_envelope_si", outcome.get("admissible_range_si"))
            if interval:
                values = [shown(x) for x in interval]
                prediction = values[0] if interval[0] == interval[1] else " to ".join(values)
                lines.append(f"    Prediction  {prediction} {units}")
            if Q(outcome.get("available_error_si", 0)) < 0:
                lines.append("    A surviving prediction falls below the required minimum."
                             if outcome["condition"] == "minimum"
                             else "    A surviving prediction exceeds the required maximum.")
            for row in outcome["requirements"]:
                flag = "PASS" if row["satisfied"] else "BLOCKED" if row["within"] else "FAIL"
                lines.append(f'    {flag}  {name}:{row["line"]}  {row["parent"] or claim} → {row["name"]}  '
                             f'{shown(row["actual"])} of {shown(row["limit"])} {units}')
    if "requirements" in result:
        graph = result["requirements"]
        for key, group in graph["groups"].items():
            label = "Ultimate requirement" if key == graph["ultimate"] else "Requirement"
            children = ", ".join(group["children"])
            lines.append(f'  {group["decision"]}  {name}:{group["line"]}  {label} {key}  '
                         f'{group["operator"]} of [{children}]')
            lines.append('    Deciding children  ' + ", ".join(group["deciding"]))
    if "transport_certificate" in result:
        count = result["transport_certificate"]["trials"]
        lines.append(f'  Lean checked the method lemmas and {count} trial balances, Courant limits and budget comparisons.')
    if "step_certificate" in result:
        proof = result["step_certificate"]
        if proof["analytic_endpoints_proved"]:
            lines.append(f'  Lean proved {proof["steps"]} component endpoints enclose the analytic tank solution.')
        else:
            lines.append(f'  Lean verified {proof["steps"]} component updates subject to derivative and existence hypotheses.')
    lines.append("  Conditional host check. Displayed values rounded. Use --output for exact evidence.")
    return "\n".join(lines)
