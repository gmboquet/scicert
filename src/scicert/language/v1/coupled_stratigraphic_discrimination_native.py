"""Replay pair discrimination using the witnessed fit reports for both date phases."""
from scicert.core.errors import require
from scicert.packages.earth_science import stratigraphic_discrimination

from . import joint_identification_native as joint

MODULE = "SciCert.UQ.CoupledStratigraphicDiscrimination"
ORIGINALS = "SciCert.UQ.CoupledStratigraphicOriginals"
METHODS = [f"{MODULE}.{name}" for name in ("fromFit_sound", "Pair.evidence", "verdict_sound")]
BINDING = "COUPLED_STRATIGRAPHIC_DISCRIMINATION_NATIVE_BINDING"
STATES = frozenset(("attained", "excluded", "unresolved"))
VERDICTS = {"first-retained": "firstRetained", "second-retained": "secondRetained", "both-retained": "bothRetained",
            "both-excluded": "bothExcluded", "baseline-excluded": "baselineExcluded", "unresolved": "unresolved"}


def _reference(src, pair, names, states, phase):
    require(type(states) is list and len(states) == 2 and all(state in STATES for state in states), BINDING)
    stem = "pair" + phase.capitalize()
    left, right = (names[(alt["archive"], alt["world"])] for alt in pair)
    syntax = f"{MODULE}.fromFit"
    expected = f"(.{states[0]},.{states[1]})"
    src.checked(stem + "States", f"({syntax} {left[0]},{syntax} {right[0]}) = {expected}")
    cases = f"({ORIGINALS}.orderedCases recovered .{phase})"
    claim = f"selectedDatedPair.Evidence .{phase} {cases} {expected}"
    src.lines.extend([
        f"theorem {stem}Evidence : {claim} := by",
        f"  rw [← {stem}States]",
        f"  exact {MODULE}.Pair.evidence {left[1]} {right[1]}",
    ])
    src.audit(stem + "Evidence")
    return stem + "Evidence", claim, expected, cases


def emit(request, finding, src, names_by_phase):
    pair = stratigraphic_discrimination.read_pair(request)
    fitted = finding["heldout_discrimination"]
    require(pair is not None and fitted.keys() == {"alternatives", "fitted"} and fitted["alternatives"] == pair, BINDING)
    alternatives = [f"⟨{joint._string(x['archive'])},{joint._string(x['world'])}⟩" for x in pair]
    src.lines.append(f"def selectedDatedPair : {MODULE}.Pair := ⟨{','.join(alternatives)}⟩")
    read = f"{MODULE}.Pair.read requestValue = some selectedDatedPair"
    registered = "selectedDatedPair.registered recovered = true"
    src.checked("selectedDatedPairAdopted", read)
    src.checked("selectedDatedPairRegistered", registered)
    claims = [("selectedDatedPairAdopted", read.replace("requestValue", "r")),
              ("selectedDatedPairRegistered", registered.replace("recovered", "(study r c ds ps)"))]
    before_proof, before_claim, before, fitted_cases = _reference(
        src, pair, names_by_phase["conditioned"], fitted["fitted"], "conditioned")
    claims.append((before_proof, before_claim.replace("recovered", "(study r c ds ps)")))
    if "heldout_validation" not in finding:
        return claims

    validation = finding["heldout_validation"]
    controls = sorted(validation["controls"])
    require(controls, BINDING)
    selected_controls = joint._list(map(joint._string, controls))
    selection_claim = (
        f"recovered.map (fun s => s.heldout.mergeSort (fun a b => a ≤ b)) = some {selected_controls}"
    )
    src.checked("datedPairHeldoutControls", selection_claim)
    claims.append(("datedPairHeldoutControls", selection_claim.replace("recovered", "(study r c ds ps)")))
    heldout = validation["heldout_discrimination"]
    require(heldout.keys() == {*fitted, "heldout", "status"}
            and all(heldout[k] == v for k, v in fitted.items()) and heldout["status"] in VERDICTS, BINDING)
    after_proof, after_claim, after, heldout_cases = _reference(
        src, pair, names_by_phase["withheld"], heldout["heldout"], "withheld")
    claims.append((after_proof, after_claim.replace("recovered", "(study r c ds ps)")))
    tag = "." + VERDICTS[heldout["status"]]
    verdict = f"{MODULE}.verdict {before} {after} = {tag}"
    src.checked("datedPairVerdict", verdict)
    sound = f"{MODULE}.Verdict.Sound {tag} selectedDatedPair {fitted_cases} {heldout_cases}"
    theorem = "original_dated_pair_discrimination"
    src.lines.extend([
        f"theorem {theorem} : {sound} := by",
        "  rw [← datedPairVerdict]",
        f"  exact {MODULE}.verdict_sound {before_proof} {after_proof}",
    ])
    src.audit(theorem)
    return [*claims, ("datedPairVerdict", verdict), (theorem, sound.replace("recovered", "(study r c ds ps)"))]
