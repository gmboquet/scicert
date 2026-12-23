"""Study dispatch permissions and scientific coverage for the public language registry.

A declaration admits a route, never a particular input, file, proof or reading.
The selected engine still checks the scientific contract and original evidence.
"""
from dataclasses import dataclass

from ..ast import LanguageError
from ..investigations import FORMAT as INVESTIGATION
from ..scientific_study_graph import PROFILE as GRAPH
from . import (diagnosis, documentary, enclosed, evidence_program, experiment, forecast, inverse,
               inverse_family, moving, portable, stage_archive, stratigraphic_history, survey_design, workflow)
from .balance import require

REGISTERED = "registered-method/v1"
_METHODS = {
    "cluster-randomization": "Check a finite one-sided cluster survival test.",
    "closed-conversion": "Compare a closed, well-mixed conversion with an end-time assay.",
    "flat-spacetime": "Check one rational boost and event pair with the pinned logic provider.",
    "interval-intersection": "Check a contradiction in the declared interval bounds.",
    "joint-search": "Calibrate the fixed search against a finite joint count law.",
    "polynomial-squares": "Check a sum-of-squares witness by rational polynomial arithmetic.",
    "shared-chronology": "Compare finite histories conditional on a common clock offset and recovery.",
}
_LEAN = ("lean", "lean_dependencies", "proof_store", "lean_timeout", "proof_environment_root",
         "proof_environment_manifest", "proof_environment_digest", "owned_library", "owned_library_digest")
_LOCKS = ("module_lock", "module_lock_sha256", "parent_module_lock", "parent_module_lock_sha256")
_PROPOSALS = ("proposal_menu", "propose", "proposal_dependency", "write_candidate")


@dataclass(frozen=True)
class _Profile:
    summary: str
    type_scope: str
    lower: str
    execute: str
    bound: str
    evidence: tuple[str, ...]
    exclusions: tuple[str, ...]
    proof: str = "unavailable"
    phase: str = "review"
    package: bool = False
    modules: bool = False
    proposal: bool = False
    field: bool = False
    journal: bool = False
    adoption: bool = False
    data_root: bool = False
    asset_limit: int = portable.ASSET_LIMIT
    total_limit: int = portable.TOTAL_LIMIT

    @property
    def phased(self):
        return self.phase in ("issue", "same_run", "explicit")

    def options(self):
        options = ["source", "output", "json", "receipt", "plan", "parent"]
        if self.modules:
            options.extend(("study_modules", "parent_dependency"))
        if self.phase in ("graph", "schedule"):
            options.extend(_LOCKS)
        if self.proposal:
            options.extend(_PROPOSALS)
        if self.phased:
            options.extend(("issue_only", "issued"))
        if self.journal:
            options.append("journal")
        if self.data_root:
            options.append("data_root")
        if self.field:
            options.append("archive_root")
        if self.adoption:
            options.extend(("adopt_plan", "adopt_plan_sha256"))
        if self.proof != "unavailable":
            options.extend(_LEAN)
        return options


_PROFILES = {
    experiment.PROFILE: _Profile(
        "Forecast an affine balance and compare confirmation measurements.",
        "Autonomous first-order affine equations, fixed forcings and instrument units.",
        "State matrix, observation schedule, invariants and threshold predicates.",
        "Euler or midpoint refinement followed by an absolute-error or first-passage comparison.",
        "At most 256 finest steps. A defect enclosure bounds the continuous solution.",
        ("Confirmation CSV in declared units", "absolute uncertainties and comparison tolerance"),
        ("Nonlinear rates", "independent timing inferred from a same-run forecast"), package=True),
    enclosed.PROFILE: _Profile(
        "Enclose trajectories for interval inputs and review end-use claims.",
        "Dimensioned equation system, interval axes, conservation laws and observations.",
        "Parameter boxes and an integration schedule split at observation times.",
        "Interval propagation, refinement, inverse constraints and claim decisions.",
        "Declared integration resources and interval bounds. Native traces allow 8192 component steps.",
        ("Input intervals and unit declarations", "observation and tolerance declarations"),
        ("Unconditional trajectory existence", "full solver correctness"),
        proof="Optional Lean check of component advances under derivative bounds. Matched reservoir "
              "equations with a positive point rate also admit analytic endpoint theorems.", package=True),
    moving.PROFILE: _Profile(
        "Compare moving-mesh transport against a characteristics solution.",
        "Reach, mesh and velocity parameters with a piecewise constant inlet.",
        "Mesh trials, schedules and comparison thresholds.",
        "Finite-volume transport, mass checks and a spatial mean absolute error comparison.",
        "Courant number at most one and a declared numerical error allowance on the finest mesh.",
        ("Reach and inlet conditions", "mesh schedule and error allowance"),
        ("Full solver proof", "automatic qualification of the spatial error model"),
        proof="Optional Lean transport lemmas and per-trial mass, Courant and budget statements "
              "conditional on the partition, moving front and host-computed bounds.", package=True),
    inverse.PROFILE: _Profile(
        "Search a finite parameter space using a typed forward model.",
        "Forward inputs, admissibility, observation components and end-use goals.",
        "Finite parameter tuples and optional geometry-derived fixed values.",
        "Evaluate admissible predictions and compare the feasible set with observations.",
        "Finite Cartesian domain and per-call limits of the inverse evaluator.",
        ("Enumerated domains and observation errors", "original geometry when selected"),
        ("Continuous optimum outside the search set",), package=True),
    inverse_family.PROFILE: _Profile(
        "Issue feasible parameter families and optionally compare later evidence.",
        "Continuous boxes, discrete choices, fit constraints and a prediction cutoff.",
        "Bounded subdivision and interval forward schedules.",
        "Issue conditional predictions before matching a complete prior issue for confirmation.",
        "Declared work and refinement limits. Unresolved boxes remain uncertain.",
        ("Prior support, fit intervals and cutoff", "frozen issue and separate confirmation when scoring"),
        ("Opening confirmation while fitting", "exhaustive identification from an incomplete cover"),
        phase="issue"),
    stratigraphic_history.PROFILE: _Profile(
        "Compare admissible event histories with dated and censored observations.",
        "Event relations, clocks, interval and ancestry declarations.",
        "Age constraints, recovery alternatives and order or gap hypotheses.",
        "Issue supported histories, then compare a retained issue with separate evidence.",
        "Bounded event, ancestry, clock and alternative rosters.",
        ("Clock and recovery assumptions", "dated or censored observations with ancestry",
         "unchanged issue for confirmation"),
        ("Treating missing dates as observed values",), phase="issue"),
    survey_design.PROFILE: _Profile(
        "Choose feasible measurements or abstain when a survey cannot resolve the decision.",
        "Response laws, support, candidate sites, clearance and costs.",
        "World-by-site reading intervals and feasible survey alternatives.",
        "Issue a design and update it only against a matched issue and actual outcomes.",
        "Finite survey choices and bounded response calls under the declared survey budget.",
        ("Candidate locations and costs", "uncertainty bands", "issued design before measured outcomes"),
        ("Outcomes during design", "unconditional identifiability"), phase="issue"),
    diagnosis.PROFILE: _Profile(
        "Attribute discrepancies on exposed development support.",
        "Typed effect functions, probes and measurement allowances.",
        "Case-wise prediction bands and challenges to attribution.",
        "Evaluate probes and retain explanations still consistent with the declared support.",
        "Finite case and probe sets with bounded calls to the effect function.",
        ("Exposed development readings", "instrument allowances and rival explanations"),
        ("Held references", "independent confirmation from a development diagnosis")),
    forecast.PROFILE: _Profile(
        "Forecast catchment ensembles and score time-separated actions.",
        "Balance model, issue clocks, sites, weather, optional process and gauge rules.",
        "Site-cycle schedules, refinement levels and conditional warning decisions.",
        "Issue only, score a recomputed prior issue, or issue and score in the same invocation.",
        "Integral substeps dividing an hour and up to six refinements. Physical discrepancy "
        "remains open without a separate bound.",
        ("Dated predictors and forcings", "event and gauge originals for scoring",
         "complete frozen forecast for a prior-issue comparison"),
        ("Held labels during issuance", "external registration or calibration inferred from replay"),
        phase="same_run", field=True, journal=True,
        asset_limit=forecast.MAX_FIELD_FILE, total_limit=2 * forecast.MAX_FIELD_FILE),
    stage_archive.PROFILE: _Profile(
        "Review exposed historical stage records against a fixed issue census.",
        "Station, clock, origin range, thresholds and source roles.",
        "Scheduled origins and an event subset aligned with gauge records.",
        "Compare parent and revised tables and the message archive.",
        "At most 20000 scheduled origins, 16 MiB per asset and 64 MiB overall.",
        ("Gauge, parent, revised and message tables", "cadence and origin window"),
        ("Prospective issuance", "independent blind comparison"), field=True,
        asset_limit=16 * 1024 * 1024, total_limit=64 * 1024 * 1024),
    workflow.PROFILE: _Profile(
        "Run a scientific workflow with explicit requests and originals.",
        "Scientific prefix, named declarations and request bindings.",
        "Resolve local references and bind a single request or a map of requests.",
        "Run the selected workflow, verify the requested claims and require replay.",
        "Bounded originals and the selected workflow's own computational limits.",
        ("One request or named requests", "selected attachments, inputs and module originals"),
        ("Pure computation with no scientific claims", "independence of a source-authored request"),
        proof="Only a supported nested workflow with a checked certificate establishes its named "
              "theorem. Selecting a Lean backend alone establishes no theorem.", package=True),
    REGISTERED: _Profile(
        "Check a registered method against its named inputs.",
        "Pinned declaration and body signature plus terminal study_inputs dataset.",
        "Resolve the approved interface and bind inline values or an original data file.",
        "Run the selected conditional method and check the declared claims.",
        "Input decoder limited to 131072 bytes, depth 32 and 16384 nodes.",
        ("Recognized interface and exact input set", "conditional protocol and claim roster",
         "logic provider for flat spacetime only"),
        ("Dispatch by module name or assurance text alone", "field validation"), package=True),
    documentary.PROFILE: _Profile(
        "Compare existing records without opening a forecast or assessment.",
        "Pure selective imports, record schemas and result dependence on every table.",
        "Compile one read-only calculation with its source closure and table bindings.",
        "Read each named documentary original and compute the declared comparison.",
        "An explicit budget of 1 to 1000000 steps is required.",
        ("Original record tables", "question, review scope and exact equation modules"),
        ("Prediction", "issuance", "authenticity inferred from matching record bytes"), modules=True),
    evidence_program.PROFILE: _Profile(
        "Separate prediction, exposed assessment and revision in one scientific program.",
        "Exact predictor and evaluator, disjoint data roles, guards and decision contract.",
        "Separate typed closures with input, stage, unit and module identities.",
        "Issue a prediction or reconstruct the selected issue before exposed comparison.",
        "Exact arithmetic under the study step budget and per-unit series limits.",
        ("Issue-time inputs and decision rule", "complete original prediction and separate assessment inputs",
         "approved plan and original equation modules for imported native prediction"),
        ("Assessment readings in prediction", "independent improvement or promotion from exposed evidence"),
        proof="Optional native result certificate for the prediction under its original bindings. "
              "Assessment, guard truth in nature and field skill remain outside the theorem.",
        phase="explicit", modules=True, proposal=True, adoption=True, data_root=True),
    GRAPH: _Profile(
        "Schedule scientific dependencies and run only enrolled scientific operations.",
        "Scientific references, input roles, units, supports and operation contracts.",
        "Source-bound experiment graph, validation, revision and custody requirements.",
        "Classify the schedule and invoke selected archive, inference, geometry, guard, "
        "forecast, review or scoring operations under their individual controls.",
        "Graph, module and operation budgets. A schedule leaves unmet obligations open.",
        ("Original graph and imported modules", "operation-specific custody and lineage where required",
         "separate selection and authorization for held scoring"),
        ("General graph execution inferred from scheduling", "release authority from a plan"),
        phase="graph", modules=True, proposal=True),
    INVESTIGATION: _Profile(
        "Plan a scientific investigation without opening data or running a solver.",
        "Typed dependencies, member references, effects, read slots and obligations.",
        "Investigation graph and ordered schedule with source and module identities.",
        "unavailable",
        "Bounded graph and module closure only. No runtime budget is granted.",
        ("Investigation source and exact imported modules", "original locks and pins when selected"),
        ("Data reads", "execution", "issue and assessment", "scientific run custody"),
        phase="schedule", modules=True),
}


def _combination(conditions, scope, *exclusions):
    return {"conditions": conditions, "scope": scope, "exclusions": list(exclusions)}


def _combinations(profile, spec):
    rows = [_combination(
        "plan, optionally with parent and receipt",
        "Inspect the source and compare the same profile. Generic studies require a reviewable source prefix. "
        "A receipt compares the complete plan.",
        "Opening measurements", "execution", "proof", "phase and archive controls")]
    if spec.modules:
        rows.append(_combination(
            "study_modules or a parent_dependency selection with a parent plan",
            "Resolve explicit source originals. An omitted parent selection inherits explicit originals only.",
            "Granting asset access by importing a module"))
    if spec.phase in ("graph", "schedule"):
        rows.append(_combination(
            "plan with module_lock or parent_module_lock",
            "Check each original lock against its separate digest and corresponding source.",
            "Unpaired digest", "parent lock without parent", "locks outside plan inspection"))
    if spec.phase == "graph":
        rows.extend([
            _combination("graph study with selected archive, geometry, mesh or inference",
                         "Check each declared operation and its host-supplied custody separately.",
                         "Predictive inference custody combined with held scoring"),
            _combination("graph study with score_archive_custody",
                         "Require a selected held validation and its own adoption.",
                         "Prediction archive custody in the same call"),
            _combination("graph study with record_review",
                         "Read only the selected enrolled comparison under its review controls.",
                         "Execution, lineage and scoring controls"),
            _combination("graph study with guard_diagnostic_originals",
                         "Diagnose the declared boundary guards on supplied originals.",
                         "Scientific run custody"),
            _combination("graph study with retrospective_compartment_custody",
                         "Run the selected prepared historical prediction in isolation.",
                         "Other operation custody", "scoring", "record review", "scientific lineage"),
        ])
    elif spec.phase == "schedule":
        rows.append(_combination("investigation without plan", "Return the schedule and open obligations.",
                                 "Receipt replay outside plan inspection", "execution controls"))
    elif spec.phase in ("review", "same_run"):
        rows.append(_combination("no phase flag", spec.execute, *spec.exclusions))
    if spec.phased:
        rows.append(_combination(
            "issue_only or the default issue" if spec.phase == "issue" else "issue_only",
            "Create a prediction or design before confirmation access.", "issued", "embedded evidence"))
        rows.append(_combination(
            "issued with a complete prior issue", "Reconstruct the issue before opening confirmation inputs.",
            "issue_only", "changed issue", "embedded evidence"))
    if spec.data_root:
        rows.append(_combination("data_root with issue_only or issued",
                                 "Read only the declared originals for each authorized phase from one selected directory.",
                                 "Source inspection", "module lookup in data", "fallback to adjacent evidence"))
    if spec.field:
        rows.append(_combination("archive_root", "Resolve declared archive/ files below the selected root.",
                                 "Directory discovery", "implicit read permission"))
    if spec.journal:
        rows.append(_combination("journal", "Record forecast paths and decisions for the selected phase.",
                                 "Using the same destination for journal and output"))
    if spec.adoption:
        rows.append(_combination(
            "adopt_plan and adopt_plan_sha256 with imported equations",
            "Reconstruct the approved plan for issue or assessment. Required for native imported prediction.",
            "A digest alone", "different original modules", "authorization of observation access by adoption"))
    if spec.proof != "unavailable":
        rows.append(_combination("approved Lean backend and pinned dependencies", spec.proof,
                                 "Proof of assumptions from successful execution", "empirical qualification"))
    if spec.package:
        rows.append(_combination(
            "pack-study or a complete embedded dataset",
            "Check the full asset set and require identical review after packing.",
            "External fallback for missing embedded inputs", "unused embedded files"))
    if spec.proposal:
        rows.append(_combination(
            "proposal_menu or propose with an authored edit policy",
            "Inspect the typed proposal. Only propose can export a candidate with write_candidate.",
            "Reading study data", "execution", "mixing proposal_dependency with study_modules"))
    if profile == REGISTERED:
        for method, scope in sorted(_METHODS.items()):
            rows.append(_combination(
                "matched interface " + method, scope,
                "Missing logic provider" if method == "flat-spacetime" else "Additional logic provider"))
    return rows


def study_profiles():
    """Return fresh JSON data. Editing a discovery result cannot change dispatch."""
    result = {}
    for key, spec in sorted(_PROFILES.items()):
        defaults = {"phase": spec.phase, "native_proof": False, "max_assets": portable.COUNT_LIMIT,
                    "max_asset_bytes": spec.asset_limit, "max_total_asset_bytes": spec.total_limit}
        if key == evidence_program.PROFILE:
            defaults.update(evidence_program.DEFAULTS)
        if spec.proof != "unavailable":
            defaults["lean_timeout_when_selected"] = 60
        if spec.phase in ("graph", "schedule"):
            # Scoped host operations do not use the ordinary study asset reader.
            defaults = {"phase": spec.phase, "authorized_reads": [], "native_proof": False}
        parse = ("Investigation declaration." if key == INVESTIGATION else
                 "Study with a terminal study_inputs dataset." if key == REGISTERED else
                 f'Study with assurance = "{key}".')
        result[key] = {
            "summary": spec.summary, "parse": parse, "type": spec.type_scope, "lower": spec.lower,
            "execute": spec.execute, "bound": spec.bound,
            "replay": ("Reconstruct and compare the source plan only." if key == INVESTIGATION else
                       "Recompute the selected phase from originals and compare the complete receipt. "
                       "Prior permissions do not transfer."),
            "proof": spec.proof, "defaults": defaults, "options": spec.options(),
            "exclusions": list(spec.exclusions) + ([] if spec.package else ["Embedding external originals"]),
            "evidence": list(spec.evidence), "combinations": _combinations(key, spec),
        }
    return result


def method_for(body, *, provider, location=None):
    """Admit the same complete interface for both review commands and study inputs."""
    from . import bindings

    method = bindings.INTERFACES.get(bindings.signature(body))
    require(method in _METHODS, "Unknown typed study interface. Use a registered method or an affine balance study",
            location)
    require(provider == (method == "flat-spacetime"), "The logic library is required only for flat spacetime", location)
    return method


def admit_method(body, inputs):
    """Check the interface and provider selection before requesting method evidence."""
    selected = any(m.kind == "property" and m["name"] == "provider" for m in inputs["members"])
    return method_for(body, provider=selected, location=inputs)


def admit(profile, node, *, plan=False, proposal=False, receipt=None, issue_only=False, issued=None,
          journal=None, proof_backend=None, archive_root=None, adopted_plan=None, adopted_plan_sha256=None,
          modules=False, locks=False, embedded=False, scientific=False, data_root=None):
    """Resolve study-level combinations before reading inputs. Engines retain all finer gates."""
    spec = _PROFILES.get(profile)
    if spec is None:
        raise LanguageError("STUDY_PROFILE", f"Unknown study profile {profile}", node.span)
    if type(issue_only) is not bool:
        raise LanguageError("STUDY_PHASE", "Use an explicit Boolean issue flag", node.span)
    adoption = adopted_plan is not None or adopted_plan_sha256 is not None
    if data_root is not None and (not spec.data_root or embedded or archive_root is not None):
        raise LanguageError("STUDY_PHASE", "Use a data root only with an unpacked evidence study", node.span)
    effects = (issue_only or issued is not None or journal is not None or proof_backend is not None
               or data_root is not None or archive_root is not None or adoption or scientific)
    if spec.phase == "schedule" and (effects or proposal or (receipt is not None and not plan)):
        raise LanguageError("INVESTIGATION_EFFECT", "a graph plan cannot issue or validate a forecast", node.span)
    if locks and (not plan or spec.phase not in ("graph", "schedule")):
        raise LanguageError("STUDY_PHASE", "Select original module locks only for graph plans", node.span)
    if modules and not spec.modules:
        raise LanguageError("STUDY_PHASE", "Only evidence, documentary and graph studies accept modules", node.span)
    if plan or proposal:
        if effects or (proposal and (not spec.proposal or plan or receipt is not None or modules)):
            raise LanguageError("STUDY_PHASE", "Inspect one supported source mode without execution", node.span)
        return spec
    if embedded and spec.phase != "schedule":
        require(spec.package, "Keep external evidence outside this study", node)
    if scientific:
        require(spec.phase == "graph", "Scoped scientific diagnostics and custody require a declared scientific graph",
                node)
    if archive_root is not None and not spec.field:
        raise LanguageError("STUDY_PHASE", "Select an archive root only for forecast or stage archives", node.span)
    if adoption:
        require(spec.adoption and adopted_plan is not None and adopted_plan_sha256 is not None,
                "Select the saved evidence plan with its approved digest and original equation modules", node)
    if (issue_only or issued is not None) and not spec.phased:
        raise LanguageError("STUDY_PROFILE", f"Forecast phases are unavailable for {profile}", node.span)
    if journal is not None and not spec.journal:
        raise LanguageError("STUDY_PROFILE", "Journals require a catchment forecast study", node.span)
    require(not (issue_only and issued is not None), "Choose either issuance or scoring", node)
    require(spec.phase != "explicit" or issue_only or issued is not None,
            "Create an issue with --issue-only first, then supply the complete prediction with --issued", node)
    if proof_backend is not None and spec.proof == "unavailable":
        raise LanguageError("STUDY_PROOF_SCOPE", "No native proof route for this study profile", node.span)
    return spec
