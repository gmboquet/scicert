"""Bind a fresh withheld reading, its evidence bands and its posterior to original documents."""
import json

from scicert.core import wire_document_native
from scicert.core.errors import require
from scicert.evidence import calibrated_proxy_posterior
from . import calibrated_posterior_native as polygon, coupled_history_native as flow
from . import joint_identification_native as joint


TRIANGULAR = "SciCert.UQ.TriangularReadingPrediction"
MEASURE = "SciCert.UQ.CalibratedPredictiveMeasure"
MODULE = "SciCert.UQ.CoupledPosteriorPredictive"
READING_LAW = "SciCert.UQ.CoupledPosteriorReadingLaw"
MODULES = (TRIANGULAR, MEASURE, READING_LAW, MODULE)
METHODS = (TRIANGULAR + ".weighted_independent_reading_event", TRIANGULAR + ".bounds_sound",
           READING_LAW + ".original_reading_event",
           MEASURE + ".replay_instrument", MEASURE + ".replay_sound", MEASURE + ".fresh_event_integral",
           MODULE + ".reconstructed_prediction")


CDF_INTEGRAL = "SciCert.UQ.AffineTriangularPredictionIntegral"
ENVELOPE_INTEGRAL = "SciCert.UQ.AffineReadingEnvelopeIntegral"
ANALYTIC = "SciCert.UQ.CalibratedReadingEnvelope"
ANALYTIC_MODULES = (CDF_INTEGRAL, ENVELOPE_INTEGRAL, ANALYTIC)
ANALYTIC_METHODS = ("SciCert.UQ.AffineLikelihoodIntegral.weighted_triangular_integral",
                    CDF_INTEGRAL + ".integral_sound", ENVELOPE_INTEGRAL + ".integral_sound",
                    ENVELOPE_INTEGRAL + ".encloses", ANALYTIC + ".cell_sound",
                    MODULE + ".reconstructed_prediction_with")


def publish_registration(src, registered):
    """Emit the original forecast and its dimensioned interval in the public report's chart."""
    finding, lines, budget = src.finding, src.lines, src.budget
    query = finding["future_reading"]
    require(type(registered) is dict and set(registered) == {"channel", "unit", "lower", "upper", "noise_law"} and
            set(query) == {*registered, "canonical_interval", "triangular_half_width", "instrument_source", "calibration_digest"} and
            all(query[k] == value for k, value in registered.items()) and
            query["noise_law"] == calibrated_proxy_posterior.FUTURE_NOISE_LAW, flow.BINDING)
    ch = query["channel"]
    instrument = finding["instruments"][ch]
    require(ch in finding["withheld_channels"] and query["instrument_source"] == instrument["source"] and
            query["calibration_digest"] == finding["calibrations"][ch] and
            query["triangular_half_width"] == instrument["triangular_half_width"], flow.BINDING)
    # Wire.Value retains object field order. Render the reported values in their
    # original request order so a semantically valid reordered chart also closes by reduction.
    raw = json.dumps({k: query[k] for k in registered}, ensure_ascii=True, separators=(",", ":")).encode("ascii")
    fragment, names = wire_document_native.render_document("publishedFutureReading", raw, source_limit=lines.remaining)
    lines.extend(fragment)
    src.audits.extend(f"{flow.NAMESPACE}.{name}" for name in names)
    lines.extend([
        "def futureField (v : Value) (name : String) : Option Value := do",
        "  let .object fs := v | none", "  fs.lookup name",
        f"def publishedFutureWidth : ℚ := {polygon._q(query['triangular_half_width'], budget)}",
    ])
    return ",".join([joint._string(ch), polygon._q(query["lower"], budget), polygon._q(query["upper"], budget),
                     polygon._band(query["canonical_interval"], budget), joint._string(query["instrument_source"]),
                     joint._string(query["calibration_digest"])])


def registration_claims(claim, expected):
    claim("originalFutureInput", lambda r, docs: f'futureField {r} "future_reading" = some publishedFutureReadingValue',
          structural=True)
    claim("originalFutureChart", lambda r, docs: f'(futureRegistration {r} {docs}).map (fun u => u.chart) = '
          'futureField publishedFutureReadingValue "unit"', structural=True)
    claim("originalFutureRegistration", lambda r, docs: f"(futureRegistration {r} {docs}).map (fun u => "
          f"(u.channel,u.lower,u.upper,u.interval,u.source,u.calibration)) = some ({expected})")


def emit(src, registered, *, integrated):
    rule = " " + ANALYTIC + ".cellMasses" if integrated else ""
    mode = " true" if integrated else ""
    proof = (f"{MODULE}.reconstructed_prediction_with {ANALYTIC}.cellMasses {ANALYTIC}.cell_sound"
             if integrated else MODULE + ".reconstructed_prediction")
    expected = publish_registration(src, registered)
    finding, lines, budget = src.finding, src.lines, src.budget

    band = lambda v: polygon._band(v, budget)
    optional = lambda v: polygon._optional(v, band)
    rows = polygon._quoted_map(finding["histories"], lambda r: "(" + band(r["future_reading_event_mass"]) + "," +
                               band(r["future_reading_complement_mass"]) + ")")
    predictions = polygon._quoted_map(finding["posteriors"], lambda r: optional(r["future_reading_probability"]))
    hull = optional(finding["future_reading_probability_over_priors"])
    kind = joint._string(finding["result_kind"])
    lines.extend([
        "def futureRegistration (r : Value) (docs : Materials) := do",
        f"  let wrapper ← docs.lookup {joint._string(src.wrapper)}", f"  let model ← docs.lookup {joint._string(src.model_id)}",
        f"  {MODULE}.registration r wrapper model{mode}",
        f"def publishedFutureMasses : List (String × (Band × Band)) := {rows}",
        f"def publishedFutureReports : List (String × Option Band) := {predictions}",
        f"def publishedFutureHull : Option Band := {hull}",
        "def futureMassChecks (r : Value) (docs : Materials) : Option Bool := do",
        "  let s ← study r docs", "  let query ← futureRegistration r docs",
        f"  return {MODULE}.rowsOK s (posteriorWorld r docs) query publishedFutureWidth publishedFutureMasses{rule}",
        "def futureReport (r : Value) (docs : Materials) := do",
        "  let s ← study r docs", f"  {MODULE}.report s publishedFutureMasses",
        "def futureKind (r : Value) (docs : Materials) := do",
        "  let s ← study r docs", "  let fitted ← s.kind", f"  let reports ← {MODULE}.report s publishedFutureMasses",
        f"  return {MODULE}.kind fitted reports",
    ])
    claims = []
    # Each expression is rendered twice from the same parameterized prefix.
    # Scientific identifiers remain literal even when they contain a local Lean name.
    def claim(name, proposition, *, structural=False):
        local = proposition("requestValue", "originalValues")
        if structural:
            lines.append(f"theorem {name} : {local} := by rfl")
            src.audit(name)
        else:
            src.checked(name, local)
        claims.append((name, proposition("r", "docs")))

    registration_claims(claim, expected)
    claim("originalFutureMasses", lambda r, docs: f"futureMassChecks {r} {docs} = some true")
    claim("originalFutureReports", lambda r, docs: f"futureReport {r} {docs} = some publishedFutureReports")
    claim("originalFutureHull", lambda r, docs: f"(futureReport {r} {docs}).map {MODULE}.hull = some publishedFutureHull")
    claim("originalFuturePosteriorKind", lambda r, docs: f"futureKind {r} {docs} = some {kind}")

    model, wrapper, target = map(joint._string, (src.model_id, src.wrapper, finding["target_id"]))
    lines.extend([
        "def physicalPrediction (r : Value) (docs : Materials) : Prop :=",
        "  ∀ s query, study r docs = some s → futureRegistration r docs = some query →",
        f"    {MODULE}.Sound s (posteriorWorld r docs) query publishedFutureWidth publishedFutureMasses",
        "theorem predictiveProbabilityFromOriginals : physicalPrediction requestValue originalValues := by",
        "  intro s query hs hq",
        "  have ws : s.registeredWeightsOK = true := by",
        "    change recovered = some s at hs", "    simpa [hs] using originalWeightsOK",
        f"  have ok : {MODULE}.rowsOK s (posteriorWorld requestValue originalValues) query",
        f"      publishedFutureWidth publishedFutureMasses{rule} = true := by",
        "    simpa [futureMassChecks,hs,hq] using originalFutureMasses",
        f"  cases hm : originalValues.lookup {model} with",
        "  | none => simp [study,hm] at hs",
        "  | some model =>",
        f"    have parsed : SciCert.UQ.CoupledPosteriorOriginals.reconstruct (n := {len(src.axes)})",
        f"        requestValue model {wrapper} {target} (fun fit name pin => recoverWorld fit originalValues name pin) = some s := by",
        "      simpa [study,hm] using hs",
        f"    exact {proof} parsed ws ok",
    ])
    src.audit("predictiveProbabilityFromOriginals")
    claims.append(("predictiveProbabilityFromOriginals", "physicalPrediction r docs"))
    return claims
