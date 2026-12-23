"""Bind predictive comparisons to the original history pair and outcome phase."""
from scicert.core.errors import require
from scicert.packages.earth_science import stratigraphic_evidence_comparison as comparison

from . import joint_identification_native as joint
from . import stratigraphic_predictive_native as predictive
from .calibrated_posterior_native import _band, _optional, _q

MODULE = "SciCert.UQ.StratigraphicEvidenceComparison"
METHODS = (MODULE + ".ratio_sound", MODULE + ".report_sound")
DATE_METHOD = MODULE + ".date_sound"
READING_METHOD = MODULE + ".reading_sound"
REGISTRATION = "publishedHistoryEvidencePair"
OUTCOMES = {
    "baseline-zero-evidence": "baselineZero",
    "baseline-normalizer-unresolved": "baselineUnresolved",
    "both-outcomes-zero": "bothZero",
    "first-favored": "firstFavored",
    "second-favored": "secondFavored",
    "within-factor": "withinFactor",
    "unresolved": "unresolved",
}


def emit(lines, audits, request, finding, budget, theorem, namespace):
    require(finding[comparison.FIELD] == request[comparison.FIELD] and comparison.read(request) is not None,
            comparison.BINDING)
    registration = request[comparison.FIELD]
    first, second = (f"({joint._string(row['archive'])},{joint._string(row['world'])})"
                     for row in registration["alternatives"])
    factor = _q(registration["minimum_factor"], budget)
    lines.append(f"def {REGISTRATION} : {MODULE}.Registration := ⟨{first},{second},{factor}⟩")
    claims = [
        ("historyEvidencePairAdopted", f"{MODULE}.read requestValue = some {REGISTRATION}"),
        ("historyEvidencePairRegistered",
         f"recovered.map (fun s => {MODULE}.registered s {REGISTRATION}) = some true"),
    ]
    for name, claim in claims:
        theorem(lines, audits, name, claim)
    if "heldout_validation" in finding:
        result = finding["heldout_validation"][comparison.FIELD]
        claims.extend(_emit_date(lines, audits, registration, result, budget, theorem, namespace))
    return claims


def _report(lines, result, registration, law, published, budget):
    require(result["registration"] == registration and result["law"] == law
            and len(result["alternatives"]) == 2 and result["status"] in OUTCOMES, comparison.BINDING)
    bounds = []
    for row in result["alternatives"]:
        require(row.keys() == {"fitted_evidence", "updated_evidence", "predictive_likelihood"}, comparison.BINDING)
        bounds.append([_band(row[k], budget) for k in ("fitted_evidence", "updated_evidence")])
    first, second = (f"⟨{old},{new}⟩" for old, new in bounds)
    predictions = [_optional(row["predictive_likelihood"], lambda b: _band(b, budget))
                   for row in result["alternatives"]]
    factor = _optional(result["first_to_second_factor"], lambda b: _band(b, budget))
    outcome = "." + OUTCOMES[result["status"]]
    lines.append(f"def {published} : {MODULE}.Report := ⟨{','.join([first, second, *predictions, factor, outcome])}⟩")


def _emit_date(lines, audits, registration, result, budget, theorem, namespace):
    published = "publishedDateHistoryEvidenceComparison"
    _report(lines, result, registration, comparison.DATE_LAW, published, budget)
    computed = f"recovered.bind (fun s => {MODULE}.dateReplay s {REGISTRATION}) = some {published}"
    theorem(lines, audits, "dateHistoryEvidenceComputed", computed)
    name = "dateHistoryEvidenceSound"
    sound = (f"(∀ s : {predictive.ORIGINALS}.Reconstruction, recovered = some s → "
             f"{MODULE}.DateSound s {REGISTRATION} {published})")
    lines.extend([
        f"theorem {name} : {sound} := by", "  intro s hs",
        f"  exact {DATE_METHOD} (by simpa [hs] using dateHistoryEvidenceComputed)",
        "    (by simpa [hs] using historyEvidencePairRegistered) (by simpa [hs] using fittedWorldRosterAndEvidence)",
        "    (by simpa [hs] using followupOriginalSupportAvailable) (by simpa [hs] using followupEvidenceNonnegative)",
        f"    ({predictive.COUPLED}.reconstructValues_sources hs)",
        "    (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation)",
        f"#print axioms {name}",
    ])
    audits.append(f"{namespace}.{name}")
    return [("dateHistoryEvidenceComputed", computed), (name, sound)]


def emit_reading(lines, audits, request, result, replay, budget, theorem, namespace):
    base = "followup" if "heldout_controls" in request else "fitted"
    published = "publishedReadingHistoryEvidenceComparison"
    _report(lines, result, request[comparison.FIELD], comparison.READING_LAW, published, budget)
    phase = predictive.DATE_PHASE
    release = predictive.RELEASED_READINGS
    computed = (f"recovered.bind (fun s => ({replay}).bind ({MODULE}.readingReplay s {REGISTRATION} {phase})) "
                f"= some {published}")
    theorem(lines, audits, "readingHistoryEvidenceComputed", computed)
    name = "readingHistoryEvidenceSound"
    sound = (f"(∀ (s : {predictive.ORIGINALS}.Reconstruction) (rs : List {predictive.UPDATE}.Replay), "
             f"recovered = some s → {replay} = some rs → {MODULE}.ReadingSound s {REGISTRATION} {phase} "
             f"{release} rs {published})")
    lines.extend([
        f"theorem {name} : {sound} := by", "  intro s rs hs hr",
        f"  exact {READING_METHOD} hr (by simpa [hs,hr] using readingHistoryEvidenceComputed)",
        f"    (by simpa [hs] using historyEvidencePairRegistered) (by simpa [hs,{phase}] using {base}WorldRosterAndEvidence)",
        f"    (by simpa [hs,{phase}] using {base}OriginalSupportAvailable) (by simpa [hs,hr] using proxyUpdateChecked)",
        f"    ({predictive.COUPLED}.reconstructValues_sources hs)",
        "    (by simpa [hs] using originalGeometry) (by simpa [hs] using originalDateSeparation)",
        f"#print axioms {name}",
    ])
    audits.append(f"{namespace}.{name}")
    return [("readingHistoryEvidenceComputed", computed), (name, sound)]
