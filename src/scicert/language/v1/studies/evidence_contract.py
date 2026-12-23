"""Read retained study meaning without authorizing a new observation or issue."""
from dataclasses import dataclass

from ..ast import LanguageError
from ..compiler import MAX_WIRE_BYTES, canonical, decode_json, digest
from ..modules import LOCK_FORMAT, source_digest


SUPPORT = "support/1"
STAGED = "staged/1"
CURRENT = "scicert-evidence-contract/2"
_CORE = frozenset(("profile", "charter", "defaults", "options", "inputs", "observations", "dependencies",
                   "cutoff", "model", "evaluator", "issue_compilation", "assessment_compilation", "decision_rule"))
_LEGACY = frozenset(("libraries", "prediction_lock", "assessment_lock"))
_EXTENSIONS = frozenset(("standard_source", "standard_sources", "module_locks", "resolution", "library_policy",
                         "roles", "focus", "checkpoints", "final_observations", "cohort", "series",
                         "proposal_control", "adoption", "authored_source_sha256"))


def _demand(ok, why):
    if not ok:
        raise LanguageError("STUDY_SCHEMA", why)


@dataclass(frozen=True)
class StudyContract:
    edition: str
    original: bytes
    decision_rule: str
    gap_basis: str | None
    prediction_lock: str | None
    assessment_lock: str | None


@dataclass(frozen=True)
class LoweredStudy:
    """Every execution path receives named roles, including conditional stages."""
    contract: StudyContract
    specification: dict
    predictor: tuple
    evaluator: tuple
    properties: dict
    # Named cohort projections, sequential checkpoints, or one series reducer.
    stages: dict[str, tuple[bytes, dict]] | list[tuple[bytes, dict]] | tuple[bytes, dict]

    def staged(self):
        return self.specification, self.predictor, self.evaluator, self.properties, self.stages


def _pin(value):
    return (type(value) is str and value.startswith("sha256:") and len(value) == 71
            and all(c in "abcdef0123456789" for c in value[7:]))


def _inventory(rows):
    _demand(type(rows) is list and rows, "Missing original module rows")
    found = {}
    for row in rows:
        _demand(type(row) is dict and type(row.get("name")) is str and type(row.get("version")) is str
                and _pin(row.get("source_sha256")), "Malformed original module")
        key = row["name"], row["version"]
        _demand(key not in found, "Conflicting original module identity")
        found[key] = row["source_sha256"]
    return found


def _phase_sources(lock, root_pin):
    _demand(lock.keys() == {"format", "root", "modules", "symbols", "linked_ast_sha256",
                            "semantic_preservation_proved", "scientific_qualification_established"}
            and lock.get("format") == LOCK_FORMAT and _pin(lock.get("linked_ast_sha256"))
            and type(lock.get("symbols")) is list,
            "Retain the complete original scicert-v1-local-module-lock/1 with every phase")
    _demand(lock["semantic_preservation_proved"] is False
            and lock["scientific_qualification_established"] is False,
            "A module lock cannot establish a theorem or scientific qualification")
    root = lock.get("root")
    _demand(type(root) is dict and root.get("source_sha256") == root_pin
            and type(root.get("name")) is str and type(root.get("version")) is str,
            "Study phase and source identity disagree")
    rows = _inventory(lock.get("modules"))
    for row in lock["modules"]:
        _demand(type(row.get("source_bytes")) is int and row["source_bytes"] > 0
                and type(row.get("imports")) is list, "Incomplete phase module")
        for edge in row["imports"]:
            _demand(type(edge) is dict and type(edge.get("name")) is str
                    and type(edge.get("version")) is str, "Incomplete phase import")
            target = edge["name"], edge["version"]
            _demand(target in rows and (
                ("source_sha256" not in edge and _pin(edge.get("package_interface_sha256")))
                or ("package_interface_sha256" not in edge and edge.get("source_sha256") == rows[target])),
                "The imported source identity differs from the phase inventory")
    for symbol in lock["symbols"]:
        _demand(type(symbol) is dict and type(symbol.get("module")) is str
                and type(symbol.get("version")) is str and _pin(symbol.get("source_sha256"))
                and rows.get((symbol["module"], symbol["version"])) == symbol["source_sha256"],
                "A phase symbol names a different source")
    _demand(rows.pop((root["name"], root["version"]), None) == root_pin, "Missing study phase root")
    return rows


def read_contract(document, *, edition=None):
    """Identify the original schema. A retained contract alone grants no authority."""
    raw = document if type(document) is bytes else canonical(document)
    spec = decode_json(raw)
    _demand(type(spec) is dict and _CORE <= spec.keys() and spec["profile"] == "evidence-study/1",
            "Expected the complete evidence-study contract")
    _demand(spec.keys() <= _CORE | _LEGACY | _EXTENSIONS | {"contract_format", "gap_basis"},
            "Unrecognized evidence-study contract field")
    tags = spec.keys() & _LEGACY
    extended = spec.keys() & _EXTENSIONS
    if "contract_format" in spec:
        _demand(spec["contract_format"] == CURRENT and edition in (None, CURRENT),
                "The declared study edition conflicts with the selected reader")
        edition = CURRENT
    else:
        _demand(edition != CURRENT,
                "An untagged study cannot be replayed as scicert-evidence-contract/2. "
                "Inspect the original with its retained edition and issue a new prediction from source.")
        _demand("gap_basis" not in spec and not (tags and extended),
                "Mixed untagged study fields cannot identify an original edition")
        if edition is None:
            edition = SUPPORT if tags else STAGED if extended else None
        _demand(edition in (SUPPORT, STAGED), "Select support/1 or staged/1 for an ambiguous untagged original")
        _demand(not ((tags and edition != SUPPORT) or (extended and edition != STAGED)),
                "Selected reader and original phase fields disagree")
    _demand(all(type(spec[k]) is dict for k in ("dependencies", "charter", "inputs", "observations",
                                               "defaults", "options")), "Malformed study roles")
    _demand(not tags or tags == _LEGACY, "Supply both original phase identities and the library list")
    locks = spec.get("module_locks")
    prediction = spec.get("prediction_lock")
    assessment = spec.get("assessment_lock")
    if tags:
        _demand(_pin(prediction) and _pin(assessment) and _inventory(spec["libraries"]),
                "Invalid study library identity")
    if edition == CURRENT:
        _demand(bool(tags) == ("module_locks" in spec), "Current study locks must retain both projections")
    if "module_locks" in spec:
        _demand(type(locks) is dict and {"prediction", "assessment"} <= locks.keys()
                and locks.keys() <= {"prediction", "assessment", "block"}
                and all(type(lock) is dict for lock in locks.values()), "Incomplete phase locks")
        pair = digest(locks["prediction"]), digest(locks["assessment"])
        _demand(not tags or (prediction, assessment) == pair, "Phase identities disagree with the original locks")
        prediction, assessment = pair
        sources = _phase_sources(locks["prediction"], spec["model"])
        _demand(sources == _phase_sources(locks["assessment"], spec["evaluator"]),
                "The two phases use different original equations")
        if tags:
            _demand(sources == _inventory(spec["libraries"]), "Library pins disagree with phase locks")
        cohort = spec.get("cohort")
        _demand(("block" in locks) == ("cohort" in spec),
                "Supply exactly the registered cohort block lock")
        if "block" in locks:
            stages = cohort.get("stages") if type(cohort) is dict else None
            block = stages.get("prediction") if type(stages) is dict else None
            _demand(type(block) is dict and type(cohort.get("enabled")) is bool
                    and _pin(block.get("source_sha256"))
                    and block.get("lock_sha256") == digest(locks["block"]),
                    "Block lock and registered prediction stage disagree")
            _demand(_phase_sources(locks["block"], block["source_sha256"]) == sources,
                    "Block and ordinary forecast use different original equations")
        if "adoption" in spec:
            approval = spec["adoption"]
            _demand(type(approval) is dict and _pin(approval.get("identity")),
                    "Retain the selected plan identity with its byte digest")
            role = "block" if type(spec.get("cohort")) is dict and spec["cohort"].get("enabled") else "prediction"
            _demand(type(approval) is dict and role in locks and _pin(approval.get("plan_sha256"))
                    and approval.get("prediction_lock") == digest(locks[role])
                    and approval.get("assessment_lock") == assessment,
                    "Adoption and selected phase locks differ")
    _demand(not ("standard_source" in spec and "standard_sources" in spec), "Ambiguous standard source selection")
    _demand(not ({"standard_source", "standard_sources", "adoption"} & spec.keys()) or locks is not None,
            "Selected equations require phase locks")
    if "standard_source" in spec or "standard_sources" in spec:
        selected = [spec["standard_source"]] if "standard_source" in spec else spec["standard_sources"]
        _demand(type(selected) is list and selected, "Empty standard source selection")
        seen = set()
        for row in selected:
            _demand(type(row) is dict and type(row.get("module")) is str and type(row.get("source")) is str
                    and row.get("version") == "1", "Invalid standard source selection")
            key = row["module"], row["version"]
            _demand(key not in seen and sources.get(key) == row.get("source_sha256")
                    == source_digest(row["source"].encode()), "Standard original and phase locks disagree")
            seen.add(key)
    if edition == STAGED:
        _demand("authored_source_sha256" not in spec,
                "The staged edition uses proposal_control for authored source identity")
    rule = spec["decision_rule"]
    _demand(rule in ("explicit-contrast/1", "positive-support-only/1", "resolved-contrast/1")
            and (rule == "resolved-contrast/1") == ("resolution" in spec), "Inconsistent decision rule")
    basis = None
    edges = spec["dependencies"]
    _demand(all(_pin(spec[key]) for key in ("model", "evaluator", "issue_compilation", "assessment_compilation"))
            and type(spec["cutoff"]) is int and spec["cutoff"] > 0, "Invalid study phase identity")
    _demand({"result", "baseline", "admissible", "effect", "comparable", "satisfied", "revision"} <= edges.keys()
            and all(type(row) is list and all(type(name) is str for name in row) for row in edges.values()),
            "Incomplete study dependencies")
    if rule == "resolved-contrast/1":
        name = spec["resolution"]
        _demand(type(name) is str and name in edges and "effect" in edges[name]
                and not {"satisfied", "revision"}.intersection(edges[name]), "Invalid measured resolution")
    pair = {"evidence_gap", "contradicted"}
    if rule == "explicit-contrast/1":
        _demand(all(type(edges.get(k)) is list for k in pair) and "effect" in edges["contradicted"],
                "An explicit contrast requires a measured contrary criterion")
        _demand(not {"satisfied", "revision", "contradicted"}.intersection(edges["evidence_gap"])
                and not {"satisfied", "revision"}.intersection(edges["contradicted"])
                # Only the first support reader allowed a contrary test
                # to consult the independently established evidence gap.
                and (edition == SUPPORT or "evidence_gap" not in edges["contradicted"]),
                "A decision cannot supply its own evidence")
        basis = "effect" if "effect" in edges["evidence_gap"] else "support"
        _demand(edition != STAGED or basis == "effect", "An original staged contrast requires an effect-based gap")
    else:
        _demand(not pair.intersection(edges), "Unexpected contrast declarations")
    _demand(edition != CURRENT or ("gap_basis" in spec and spec["gap_basis"] == basis),
            "The recorded gap basis disagrees with its dependencies")
    return StudyContract(edition, raw, rule, basis, prediction, assessment)


@dataclass(frozen=True)
class RetainedStudy:
    """A read-only description. No data access, proof transfer or replay."""

    original: bytes
    original_sha256: str
    edition: str
    phase: str
    source_sha256: str
    checker: str
    registry: str
    decision_rule: str
    gap_basis: str | None
    disposition: str | None
    plan_identity: str | None
    prediction_lock: str | None
    assessment_lock: str | None


def _saved_decision(report, contract):
    # Keep the recorded vocabulary. The two historical readers also
    # differed in the treatment of a string containing only whitespace.
    direction = {"SUPPORTED": "POSITIVE", "CONTRADICTED": "NEGATIVE",
                 "CONFLICTING_CRITERIA": "CONFLICT", "INSUFFICIENT_EVIDENCE": "INSUFFICIENT_EVIDENCE",
                 "UNRESOLVED": "UNRESOLVED"}
    original = report.get("disposition")
    _demand(type(original) is str and type(report.get("assessment")) is dict,
            "An assessed study requires its original criterion and measurements")
    staged = contract.edition == STAGED
    sign = original if staged else direction.get(original)
    _demand(sign in direction.values(), "The recorded disposition belongs to another study edition")
    if contract.edition == CURRENT:
        _demand(report.get("contrast_disposition") == sign, "The two recorded decision labels disagree")
    status = {"POSITIVE": "SUPPORTED", "NEGATIVE": "REFUTED"}.get(sign, "INCONCLUSIVE")
    _demand(report.get("status") == status, "The retained status contradicts its decision label")
    _demand(not (contract.decision_rule == "positive-support-only/1"
                 and sign not in ("POSITIVE", "UNRESOLVED")),
            "An unmet positive criterion cannot establish a contrary decision")
    _demand(not (contract.decision_rule == "resolved-contrast/1"
                 and sign in ("CONFLICT", "INSUFFICIENT_EVIDENCE")),
            "A resolution gate cannot supply an explicit contrary criterion")


def read_retained_study(raw, *, original_sha256, edition=None):
    """Inspect an independently pinned evidence plan or receipt.

    Preserve original bytes even for noncanonical whitespace. Only full
    reconstruction in the selected implementation can confirm a finding.
    """
    from . import REVIEW

    _demand(type(raw) is bytes and 0 < len(raw) <= MAX_WIRE_BYTES
            and _pin(original_sha256) and source_digest(raw) == original_sha256,
            "Select the unchanged original study document with its independent byte digest")
    report = decode_json(raw)
    _demand(type(report) is dict and report.get("format") == REVIEW and report.get("command") == "study"
            and type(report.get("module")) is str and report["module"]
            and all(_pin(report.get(k)) for k in ("source_sha256", "checker", "registry")),
            "Retain the complete study review including source, checker and registry identities")
    _demand(report.get("kernel_proof_established") is False
            and report.get("empirical_qualification_established") is False
            and all(report.get(k, False) is False for k in
                    ("eligible_for_training", "independent_improvement", "promotion_authorized")),
            "A retained study cannot widen its proof scope or confer authority")
    plan = report.get("profile") == "scicert-author-study-plan/1"
    if plan:
        _demand(report.get("target") == "evidence-study/1" and report.get("status") == "SOURCE_ONLY"
                and report.get("reads") == [] and report.get("promotion_authorized") is False
                and not report.keys() & {"issuance", "specification", "assets", "disposition", "assessment"},
                "Restore the source-only evidence plan without results")
        _demand(report.get("identity") == digest({k: v for k, v in report.items() if k != "identity"}),
                "The saved plan identity disagrees with its original fields")
        phase = "plan"
    else:
        _demand(report.get("profile") == "evidence-study/1"
                and not report.keys() & {"contract", "identity", "target"}
                and report.get("authority") == "exposed-development-only"
                and type(report.get("assets")) is dict and all(_pin(p) for p in report["assets"].values())
                and type(report.get("proof")) is dict, "Restore the complete evidence receipt and its proof scope")
        phase = report.get("issuance")
        _demand(phase in ("prediction_only", "incomplete_prediction", "checkpoint", "incomparable",
                          "incomplete_comparison", "exposed_assessment"), "Unknown evidence receipt phase")
    spec = report.get("contract" if plan else "specification")
    _demand(type(spec) is dict, "Missing retained study specification")
    contract = read_contract(spec, edition=edition)
    if plan:
        _demand(report.get("decision_rule", contract.decision_rule) == contract.decision_rule,
                "Study plan and its retained contract disagree")
    else:
        _demand(contract.edition == CURRENT or "contrast_disposition" not in report,
                "The dual decision vocabulary belongs to a current study")
        if phase in ("incomparable", "incomplete_comparison", "exposed_assessment"):
            _demand(_pin(report.get("issued_sha256")), "Retain the exact predecessor of this assessment")
        else:
            _demand(not report.keys() & {"issued_sha256", "disposition", "contrast_disposition", "assessment"},
                    "An issue or checkpoint cannot contain a final assessment")
        if phase == "checkpoint":
            _demand(type(spec.get("checkpoints")) is list and type(report.get("checkpoints")) is list
                    and 0 < len(report["checkpoints"]) <= len(spec["checkpoints"]),
                    "Restore the saved checkpoint prefix")
        if phase == "exposed_assessment":
            _saved_decision(report, contract)
        else:
            _demand(report.get("status") == "INCONCLUSIVE", "An incomplete comparison cannot decide a study")
    return RetainedStudy(raw, original_sha256, contract.edition, phase, report["source_sha256"],
                         report["checker"], report["registry"], contract.decision_rule, contract.gap_basis,
                         report.get("disposition"), report.get("identity"),
                         contract.prediction_lock, contract.assessment_lock)
