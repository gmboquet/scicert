"""Bind an adopted reading conflict to the original dated world in GeoLean."""
from scicert.core.errors import require
from scicert.evidence import affine_feasibility_native as feasibility
from scicert.packages.earth_science import stratigraphic_reading_conflict

from . import calibrated_projection_native as physical
from . import coupled_attainment_native as attained
from . import joint_identification_native as joint

MODULE = "SciCert.UQ.CoupledStratigraphicReadingConflict"
METHODS = [f"{MODULE}.{name}" for name in ("Witness.sound", "excludeAll_sound", "Review.sound", "Review.Sound.verdict")]
BINDING = "COUPLED_STRATIGRAPHIC_CONFLICT_NATIVE_BINDING"
VERDICTS = {"compatible": "compatible", "minimal-conflict": "minimalConflict",
            "nonminimal-conflict": "nonminimalConflict", "unresolved": "unresolved"}


def _ordered(probes, names):
    return sorted(names, key=lambda name: (len(probes[name]["nominal_bands"]), name))


def _outcome(src, source, names, result, trees, phase_cells, phase_cases, pin):
    status = result["status"]
    if status == "attained":
        require(trees is None and result.keys() == {"status", "witness"}, BINDING)
        item = result["witness"]
        require(item.keys() == {"calibration_cell", "bands", "point"} and item["bands"].keys() == set(names),
                BINDING)
        cell = attained._natural(item["calibration_cell"])
        matching = [raw for label, raw in zip(phase_cells, phase_cases, strict=True)
                    if label["calibration_cell"] == item["calibration_cell"]]
        require(len(matching) == 1 and pin in matching[0][2], BINDING)
        order = _ordered(matching[0][2][pin]["channels"], names)
        indices = joint._list(attained._natural(item["bands"][name]) for name in order)
        return f".attained ⟨{cell},{indices},{attained._point(src, item['point'])}⟩"
    require(result.keys() == {"status"}, BINDING)
    if status == "unresolved":
        require(trees is None, BINDING)
        return ".unresolved"
    require(status == "excluded" and len(trees) == len(phase_cells), BINDING)
    terms = []
    for index, (rows, feasibility_cert, projection) in enumerate(trees):
        if projection is None:
            terms.append("(.exclude " + feasibility._numbers(feasibility_cert["multipliers"], src.budget) + ")")
        else:
            ordered = _ordered(projection["channels"], names)
            terms.append(physical._tree(src.lines, f"{source}Cell{index}", tuple(rows), projection, ordered, src.budget))
    return ".excluded " + joint._list(terms)


def emit(request, finding, raw_modes, sources):
    query = stratigraphic_reading_conflict.read_query(request, history_set="histories" in finding)
    require(query is not None and "reading_conflict" in finding, BINDING)
    report = finding["reading_conflict"]
    require(report.keys() == {*query, "status", "cited", "deletions"}
            and all(report[k] == v for k, v in query.items()), BINDING)
    archive, world, names = (query[key] for key in ("archive", "world", "readings"))
    mode = finding["histories"][archive] if "histories" in finding else finding
    require(mode["reading_conflict"] == report, BINDING)
    src = sources[archive]
    mode_raw = raw_modes[archive]
    heldout = query["phase"] == "heldout"
    cells = (mode["heldout_validation"] if heldout else mode)["cells"]
    cases = mode_raw["withheld" if heldout else "fit"]
    certs, pin = mode_raw["reading_conflict"], mode_raw["worlds"][world]
    deletions = report["deletions"]
    require(deletions.keys() == certs["deletions"].keys()
            and deletions.keys() == set(names if report["cited"]["status"] == "excluded" else []), BINDING)
    cited = _outcome(src, "CitedReading", names, report["cited"], certs["cited"], cells, cases, pin)
    terms = []
    for index, (name, deletion) in enumerate(sorted(deletions.items())):
        remaining = [k for k in names if k != name]
        term = _outcome(src, f"DeletedReading{index}", remaining, deletion, certs["deletions"][name], cells, cases, pin)
        terms.append(f"({joint._string(name)},{term})")
    phase = "withheld" if heldout else "conditioned"
    src.lines.extend([
        f"def citedReadingsReview : {MODULE}.Review :=",
        f"  ⟨⟨{joint._string(archive)},{joint._string(world)},.{phase},"
        + joint._list(map(joint._string, names)) + f"⟩,{cited},{joint._list(terms)}⟩",
    ])
    require(report["status"] in VERDICTS, BINDING)
    result = "." + VERDICTS[report["status"]]
    adopted = f"{MODULE}.Query.read requestValue = some citedReadingsReview.query"
    verdict = f"citedReadingsReview.verdict = {result}"
    src.checked("citedReadingsAdopted", adopted)
    src.checked("citedReadingsChecked", "citedReadingsReview.checked recovered = true")
    src.checked("citedReadingsVerdict", verdict)
    theorem = "original_cited_reading_review"
    content = " ∧\n    ".join([adopted, verdict, "citedReadingsReview.Sound recovered",
                               "citedReadingsReview.VerdictSound recovered"])
    src.lines.extend([
        f"theorem {theorem} : {content} := by",
        f"  have verified := {MODULE}.Review.sound citedReadingsChecked",
        f"  exact ⟨citedReadingsAdopted,citedReadingsVerdict,verified,{MODULE}.Review.Sound.verdict verified⟩",
    ])
    src.audit(theorem)
    return theorem, content.replace("requestValue", "r").replace("recovered", "(study r c ds ps)")
