"""Bind jointly calibrated readings to the original target-probe clock and reset trajectory."""
from pathlib import Path

from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_source import SourceLines
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import coupled_guarded_epoch as evidence
from . import coupled_guarded_observations_native as obs
from . import coupled_guarded_epoch_conflict_native as conflict
from . import coupled_guarded_epoch_dates_native as dates
from . import coupled_guarded_epoch_exact_native as exact
from . import coupled_guarded_epoch_readout_native as readout

FORMAT = "scicert-native-coupled-guarded-epoch/1"
NAMESPACE = "SciCertCoupledGuardedEpoch"
ORIGINAL_THEOREM = "originalGuardedEpoch"
MODULE = "SciCert.UQ.CoupledGuardedEpoch"
AGE = "SciCert.UQ.CoupledGuardedEpochAge"
POST_RESET_CLAIM = "original_post_reset_branches_kernel_checked"
GUARD_DATE_CLAIM = "original_earliest_guard_acquisition_windows_kernel_checked"
BINDING = "COUPLED_GUARDED_EPOCH_NATIVE_BINDING"
READER, SENSOR, G, T, CHILD, AT = obs.READER, obs.MODULE, obs.G, obs.T, obs.CHILD, obs.AT
SCALE, AFFINE, guarded, joint, polygon = obs.SCALE, obs.AFFINE, obs.guarded, obs.joint, obs.polygon
PARAMS = f"{T}.window {T}.above {T}.guardRecord.threshold {SCALE} {G}.responseLaw"
HIT = guarded.HIT
MEET = "SciCert.UQ.CalibratedSensitivity.meet"
dynamics_receipt = guarded.dynamics_receipt
checked_prior_age_receipt = guarded.checked_prior_age_receipt
prior_age_claims = guarded.prior_age_claims


def chain_claims(finding, audits):
    return obs.chain_claims(finding, audits, namespace=NAMESPACE)


def point_guard_claims(finding, audits):
    witnesses = finding.get("acquisition_witness_by_law", {})
    laws = {pin for pin, point in witnesses.items() if "guard_endpoint" in point}
    expected = {f"{NAMESPACE}.pointHitOriginal{i}" for i, (_, row) in enumerate(sorted(finding["worlds"].items()))
                if row["dynamics"] in laws}
    require({a for a in audits if a.startswith(f"{NAMESPACE}.pointHitOriginal")} == expected
            and (not laws or finding["format"] == evidence.READOUT_RESULT), BINDING)
    if not laws:
        return {}
    return {"original_fitted_point_guards_kernel_checked": True, "original_fitted_point_guard_laws": sorted(laws)}


def post_reset_claims(finding, audits):
    if finding["format"] != evidence.READOUT_RESULT:
        return {}
    branches = finding["branches_by_law"]
    names = [f"{stem}{j}" for j in range(len(branches)) for stem in ("epochBranches", "registeredGuardDate")]
    worlds = sorted(finding["worlds"].items())
    names.extend(f"{stem}{i}" for i in range(len(worlds)) for stem in ("epochTerminalBound", "guardDateBound"))
    laws = tuple(dict.fromkeys(row["dynamics"] for _, row in worlds))
    names.extend(f"activeLawTransport{j}" for j, pin in enumerate(laws) if dates.effective_window(finding, pin) is not None)
    names.extend(f"lawAgeInside{i}" for i, (_, row) in enumerate(worlds) if dates.effective_window(finding, row["dynamics"]) is not None)
    require(all(row["no_hit"] == [] for row in branches.values())
            and all(f"{NAMESPACE}.{name}" in audits for name in names), BINDING)
    return {POST_RESET_CLAIM: True, GUARD_DATE_CLAIM: True}


def exact_projection_claims(finding, audits):
    return exact.claims(finding, audits, NAMESPACE) if finding["format"] == evidence.READOUT_RESULT else {}


def reading_conflict_claims(finding, audits):
    return conflict.claims(finding, audits, NAMESPACE) if finding["format"] == evidence.READOUT_RESULT else {}


def _checked(lines, audits, name, stmt):
    obs._checked(lines, audits, name, stmt, NAMESPACE)
    return stmt, name


def _audit(lines, audits, name):
    obs._audit(lines, audits, name, NAMESPACE)


def _marker(finding, budget):
    return "guardedEpochInputs_" + raw_digest(canonical(finding, budget.limits))[7:]


def _clock(lines, audits, finding, axes, projection, budget):
    require(finding["epoch"] == "original-target-probe-age", BINDING)
    profile = finding["epoch_age"]
    require(profile.keys() == {"constant", "coefficients"} and profile["coefficients"].keys() <= set(axes), BINDING)
    pin = joint._string(finding["physical_model"])
    coeffs = joint._list(polygon._q(profile["coefficients"].get(a, "0/1"), budget) for a in axes)
    basis = finding["epoch_age_basis"]
    require(basis in ("coordinate-box", "constrained-prior") and (projection is not None) == (basis == "constrained-prior"), BINDING)
    lp = guarded.passage.worlds.projection
    tree = "none"
    if projection is not None:
        lines.append(f"def priorAgeTree : {lp.TREE}.Tree := {lp._leaf(projection,budget)}")
        tree = "some priorAgeTree"
    obs._capture(lines, audits, "epochAge", canonical(profile, budget.limits), NAMESPACE)
    lines.extend([f"def epochForm : SciCert.Statistics.ContinuousForwardOriginals.Form := ⟨{polygon._q(profile['constant'],budget)},{coeffs}⟩",
                  f"def epochBounds : ℚ × ℚ := {obs.inverse._band(finding['epoch_age_bounds'],budget)}",
                  f"def ageBox : ℚ × ℚ := {obs.inverse._band(finding['epoch_age_box'],budget)}",
                  f"def ageBasis : String := {joint._string(basis)}",
                  f"def ageTree : Option {lp.TREE}.Tree := {tree}",
                  f"def delta : ℚ × ℚ := {obs.inverse._band(finding['terminal_shift_bounds'] or ['0/1', '0/1'],budget)}",
                  f"def possibleTerminal : List (ℚ × ℚ) := {obs._bands(finding['possible_terminal_preimage'],budget)}",
                  f"def guaranteedTerminal : List (ℚ × ℚ) := {obs._bands(finding['guaranteed_terminal_preimage'],budget)}"])
    captured = f"{READER}.registeredAge docs {pin} epochAgeValue = some epochForm"
    _checked(lines, audits, "originalAgeForm", captured.replace("docs ", f"{CHILD}.originalValues "))
    return [(captured, "originalAgeForm"), ("Grammar.ByteDocument epochAgeBytes epochAgeValue", "epochAgeValid"),
            _checked(lines, audits, "windowContainsEpoch",
                     f"{T}.window.lower ≤ epochBounds.1 ∧ epochBounds.1 ≤ epochBounds.2 ∧ epochBounds.2 ≤ {T}.window.upper")]


def _sensor_bounds(lines, audits, finding, budget):
    if finding["format"] in evidence.DATED_RESULTS:
        admitted = obs._optional_bounds(finding["admissible_epoch_age_bounds"], budget)
        lines.extend([f"def readingDates := entries.map {READER}.Entry.date",
                      f"def admittedDates : Option (ℚ × ℚ) := {admitted}",
                      "def acquisitionBounds := admittedDates.getD epochBounds",
                      "def datesAccept (a : ℝ) := ∀ d ∈ readingDates, SciCert.UQ.ProxyCalibration.inside d a"])
        proofs = [
            _checked(lines, audits, "dateWindowChecked", f"{dates.MODULE}.dateWindow epochBounds readingDates = admittedDates"),
            _checked(lines, audits, "originalShift", f"admittedDates.map ({MODULE}.shift {T}.window.upper {G}.responseLaw.rate) = " +
                     ("none" if finding["admissible_epoch_age_bounds"] is None else "some delta")),
            _checked(lines, audits, "shiftedInverse",
                     f"(if admittedDates.isSome then {MODULE}.possible delta jointIntervals else []) = possibleTerminal ∧ "
                     f"(if admittedDates.isSome then {MODULE}.guaranteed delta jointIntervals else []) = guaranteedTerminal"),
        ]
        if finding["admissible_epoch_age_bounds"] is not None:
            proofs.append(_checked(lines, audits, "activeDates", "admittedDates = some acquisitionBounds"))
            lines.extend([
                f"theorem activeDateWindow : {dates.MODULE}.dateWindow epochBounds readingDates = some acquisitionBounds :=",
                "  dateWindowChecked.trans activeDates",
                f"theorem acquisitionShift : {MODULE}.shift {T}.window.upper {G}.responseLaw.rate acquisitionBounds = delta := by",
                "  have h := originalShift; rw [activeDates] at h; exact Option.some.inj h",
                f"theorem activePossible : {MODULE}.possible delta jointIntervals = possibleTerminal := by",
                "  have h := shiftedInverse.1; rw [activeDates] at h; exact h",
                f"theorem activeGuaranteed : {MODULE}.guaranteed delta jointIntervals = guaranteedTerminal := by",
                "  have h := shiftedInverse.2; rw [activeDates] at h; exact h",
            ])
        if finding["admissible_epoch_age_bounds"] == finding["epoch_age_bounds"]:
            proofs.append(_checked(lines, audits, "fullAdmittedDates", "admittedDates = some epochBounds"))
            lines.extend([f"theorem fullDateWindow : {dates.MODULE}.dateWindow epochBounds readingDates = some epochBounds :=",
                          "  dateWindowChecked.trans fullAdmittedDates"])
        return proofs
    covered_dates = "entries.all (fun e => decide (e.date.1 ≤ epochBounds.1 ∧ epochBounds.2 ≤ e.date.2)) = true"
    return [_checked(lines, audits, "declaredEpochDates", covered_dates),
            _checked(lines, audits, "originalShift", f"{MODULE}.shift {T}.window.upper {G}.responseLaw.rate epochBounds = delta"),
            _checked(lines, audits, "shiftedInverse",
                     f"{MODULE}.possible delta jointIntervals = possibleTerminal ∧ {MODULE}.guaranteed delta jointIntervals = guaranteedTerminal")]


def _laws(lines, audits, finding, laws, certificates, budget):
    require(finding["guaranteed_hit_by_law"].keys() == laws.keys(), BINDING)
    exclusions = finding.get("acquisition_date_exclusions_by_law", {})
    refinements = finding.get("acquisition_date_refinements_by_law", {})
    triggered_only = finding["format"] == evidence.READOUT_RESULT
    if triggered_only:
        require(finding["acquisition_age_window_by_law"].keys() ==
                finding["earliest_possible_hit_by_law"].keys() == laws.keys(), BINDING)
    claims = []
    for pin, j in laws.items():
        branches = finding["branches_by_law"][pin]
        wire = ["immediate", "delayed", "no_hit"]
        require(branches.keys() == set(wire), BINDING)
        groups = joint._list(obs._bands(branches[name], budget) for name in wire)
        if triggered_only:
            require(branches["no_hit"] == [], BINDING)
        no_hit = "none" if triggered_only else f"{G}.branches{j}.noHit"
        base = joint._list((f"{G}.branches{j}.immediate", f"{G}.branches{j}.delayed", no_hit))
        before = f"{MODULE}.triggeredRegions {G}.branches{j}" if triggered_only else f"{guarded.ORIGINALS}.regions [{G}.branches{j}]"
        lines.extend([f"def before{j} := {before}",
                      f"def clipped{j} : List (List (ℚ × ℚ)) := {groups}",
                      f"def after{j} := {AFFINE}.normalize clipped{j}.flatten"])
        empty_dates = finding["format"] in evidence.DATED_RESULTS and dates.effective_window(finding, pin) is None
        delta, possible = "delta", "possibleTerminal"
        if triggered_only:
            root = finding["earliest_possible_hit_by_law"][pin]
            wire = obs._optional_bounds(dates.effective_window(finding, pin), budget)
            earliest = "none"
            if root is not None:
                lines.append(f"def earliestHit{j} : ℚ := {polygon._q(root,budget)}")
                earliest = f"some earliestHit{j}"
            delta, possible = f"lawShift{j}", f"lawPossible{j}"
            lines.extend([f"def possibleHit{j} : Option ℚ := {earliest}",
                          f"def lawDates{j} : Option (ℚ × ℚ) := {wire}",
                          f"def lawAge{j} := lawDates{j}.getD epochBounds",
                          f"def {delta} := {MODULE}.shift {T}.window.upper {G}.responseLaw.rate lawAge{j}",
                          f"def {possible} := if lawDates{j}.isSome then {MODULE}.possible {delta} jointIntervals else []",
                          f"def lawGuaranteed{j} := if lawDates{j}.isSome then {MODULE}.guaranteed {delta} jointIntervals else []"])
            clock_claim = (f"{HIT}.first {T}.rows{j} true = possibleHit{j} ∧ "
                           f"{dates.MODULE}.guardDateWindow admittedDates possibleHit{j} = lawDates{j}")
            claims.append(_checked(lines, audits, f"registeredGuardDate{j}", clock_claim))
            if not empty_dates:
                transports = (f"{MODULE}.possible {delta} jointIntervals = {possible} ∧ "
                              f"{MODULE}.guaranteed {delta} jointIntervals = lawGuaranteed{j}")
                claims.append(_checked(lines, audits, f"activeLawTransport{j}", transports))
        if pin in certificates:
            report = exclusions[pin] if pin in exclusions else refinements[pin]
            claims.append(dates.projection_trees(lines, audits, j, report, certificates[pin], budget, NAMESPACE,
                                                 guard_limited=triggered_only))
        domain = "True" if empty_dates else f"{SENSOR}.domainOK {SCALE} sensors ({MODULE}.observationCover {delta} before{j}) = true"
        if pin in exclusions:
            projected = f"after{j} = [] ∧ clipped{j} = [[], [], []]"
        else:
            terminal = possible
            if pin in refinements:
                terminal = f"refinedTerminal{j}"
                lines.append(f"def {terminal} := {dates.MODULE}.terminalBands {T}.window.upper {G}.responseLaw.rate "
                             f"refinedDateRegions{j} jointIntervals")
            projected = (f"{MEET} before{j} {terminal} = after{j} ∧ "
                         f"{base}.map (fun b => {MEET} b.toList {terminal}) = clipped{j}")
        claims.append(_checked(lines, audits, f"epochBranches{j}", f"{domain} ∧ {projected}"))
        root = finding["guaranteed_hit_by_law"][pin]
        if root is None:
            claim = f"{HIT}.first {T}.rows{j} false = none"
        else:
            lines.append(f"def hitBy{j} : ℚ := {polygon._q(root,budget)}")
            early = _early_root(finding, pin)
            claim = (f"{HIT}.first {T}.rows{j} false = some hitBy{j} ∧ "
                     + (f"hitBy{j} ≤ epochBounds.1" if early else f"epochBounds.1 < hitBy{j}"))
        claims.append(_checked(lines, audits, f"registeredRoot{j}", claim))
    return claims


def _early_root(finding, pin):
    root = finding["guaranteed_hit_by_law"][pin]
    return root is not None and guarded.endpoint(root) <= guarded.endpoint(finding["epoch_age_bounds"][0])


def _paired_terminal_bound(lines, audits, i, j, world, dimension, *, triggered_only):
    claim = (f"∀ w : {world}, {T}.source{i} fit docs = some w → "
             f"∀ (z : Fin {dimension} → ℝ) (Y : ℝ → Fin w.states.length → ℝ), "
             f"{HIT}.OriginalPaths w true z Y → ∀ y x, {MODULE}.AtEpoch w {PARAMS} z Y y x → "
             f"{AFFINE}.covers y before{j}")
    name = f"epochTerminalBound{i}"
    lines.extend([f"theorem {name} : {claim.replace('fit docs',AT)} := by",
                  "  intro w hw z Y path y x paired"])
    if triggered_only:
        lines.extend([f"  exact {MODULE}.triggered_enclosed w {PARAMS} {G}.branches{j} ({G}.branchSound{i} w hw)",
                      f"    z Y (({T}.originalPaths{i} w hw z Y).mpr path) y x paired"])
    else:
        lines.extend([f"  have terminal := {MODULE}.epoch_terminal w {PARAMS} z Y y x paired",
                      f"  exact ({G}.worldTerminal{i} w hw z Y path y terminal).1"])
    _audit(lines, audits, name)
    return claim, name


def _guard_date_bound(lines, audits, i, j, world, dimension, target, *, has_fit, has_root, has_dates):
    inside = "SciCert.UQ.ProxyCalibration.inside"
    age = "w.targetProbe.age.value z"
    left = (f"∀ w : {world}, {T}.source{i} fit docs = some w → "
            f"∀ (z : Fin {dimension} → ℝ) (Y : ℝ → Fin w.states.length → ℝ), "
            f"{HIT}.OriginalPaths w true z Y → ∀ y x, {MODULE}.AtEpoch w {PARAMS} z Y y x → datesAccept ({age}) → ")
    result = f"∃ b, lawDates{j} = some b ∧ {inside} b ({age})"
    claim, name = left + result, f"guardDateBound{i}"
    lines.extend([f"theorem {name} : {claim.replace('fit docs',AT)} := by",
                  "  intro w hw z Y path y x paired accepted",
                  f"  have fitted := ({T}.originalPaths{i} w hw z Y).mpr path"])
    if not has_fit:
        lines.append(f"  exact ({T}.emptyFit{i} w hw ⟨z,Y,fitted⟩).elim")
    else:
        admit = (f"{guarded.passage.worlds.WINDOW}.admitted w {T}.window = true ∧ "
                 f"(w.states.get w.targetProbe.state).name = {joint._string(target)}")
        mesh = (f"{HIT}.rowsOK w {T}.window {T}.above {T}.threshold {T}.rows{j} = true ∧ "
                f"{guarded.passage.ORIGINALS}.checkedEndpoints w {T}.rows{j} {T}.points{j} = true")
        lines.extend([f"  have data : ({admit}) ∧ ({mesh}) := by simpa [hw] using {T}.meshChecked{i}",
                      f"  have bounds := {guarded.passage.ORIGINALS}.endpoints_sound w {T}.rows{j} {T}.points{j} data.2.2",
                      f"  have sound := {HIT}.world_sound w {T}.window {T}.above {T}.threshold true {T}.rows{j} data.1.1 data.2.1 bounds",
                      "  obtain ⟨t,first,byAge,_,_,_⟩ := paired",
                      f"  have hit : {HIT}.Hit w {T}.window {T}.above {T}.threshold Y t := by",
                      f"    rw [{T}.guardScale]; exact first.1"])
        if not has_root:
            lines.append(f"  exact (sound.noHit registeredGuardDate{j}.1 z Y fitted t hit).elim")
        else:
            lines.extend([f"  have earliest := (sound.noEarlier earliestHit{j} registeredGuardDate{j}.1 z Y fitted t hit).trans byAge",
                          f"  obtain ⟨d,calendar,inCalendar⟩ := ({dates.MODULE}.dateWindow_iff epochBounds readingDates _).mpr",
                          f"    ⟨ageContains{i} w hw z path.1,accepted⟩",
                          "  have registered := dateWindowChecked.symm.trans calendar",
                          f"  obtain ⟨b,insideWindow,contains⟩ := ({dates.MODULE}.guardDateWindow_iff d earliestHit{j} _).mpr",
                          "    ⟨inCalendar,earliest⟩",
                          f"  exact ⟨b,by rw [← registeredGuardDate{j}.2,registered]; exact insideWindow,contains⟩"])
    _audit(lines, audits, name)
    facts = [(claim, name)]
    if has_dates:
        claim, label = left + f"{inside} lawAge{j} ({age})", f"lawAgeInside{i}"
        lines.extend([f"theorem {label} : {claim.replace('fit docs',AT)} := by",
                      "  intro w hw z Y path y x paired accepted",
                      f"  obtain ⟨b,reported,insideBand⟩ := {name} w hw z Y path y x paired accepted",
                      f"  simpa only [lawAge{j},reported,Option.getD_some] using insideBand"])
        _audit(lines, audits, label)
        facts.append((claim, label))
    return facts


def _relations(lines, count, world, *, dated):
    sources = [("terminalState", "ℝ → Prop", "y", f"{G}.terminal w Y y"),
               ("epochPair", "ℝ → ℝ → Prop", "y, x", f"{MODULE}.AtEpoch w {PARAMS} z Y y x" +
                (" ∧ datesAccept (w.targetProbe.age.value z)" if dated else ""))]
    for name, result, args, meaning in sources:
        lines.append(f"def {name} (fit : Value) (docs : {CHILD}.Materials) : Nat → {result}")
        for i in range(count):
            lines.append(f"  | {i}, {args} => ∃ w : {world}, {T}.source{i} fit docs = some w ∧ ∃ z Y, "
                         f"{HIT}.OriginalPaths w true z Y ∧ {meaning}")
        lines.append("  | _, " + ", ".join("_" for _ in args.split(",")) + " => False")


def _early(lines, audits, i, j, dimension, active, target, projected, *, dated=False, witness=False):
    world = f"{guarded.passage.flow.ORIGINALS}.World {dimension}"
    checked = f"(w : {world}) (hw : {CHILD}.checkedWorld{i} = some w)"
    dates = f"w.targetProbe.age = epochForm ∧ w.targetProbe.age.range _ w.box = ageBox ∧ {AGE}.check w ageBox epochBounds ageBasis ageTree = true"
    _checked(lines, audits, f"originalClock{i}", f"{CHILD}.checkedWorld{i}.map (fun w => decide ({dates})) = some true")
    lines.append(f"theorem epochClock{i} {checked} : {dates} := by simpa [hw] using originalClock{i}")
    age_range = (f"∀ z, SciCert.Statistics.AffineFeasibility.Fits {dimension} w.prior z → "
                 "SciCert.UQ.ProxyCalibration.inside epochBounds (w.targetProbe.age.value z)")
    lines.append(f"theorem ageContains{i} {checked} : {age_range} := {AGE}.sound w _ _ _ _ (epochClock{i} w hw).2.2")
    exact = ("∀ t : ℝ, SciCert.UQ.ProxyCalibration.inside epochBounds t ↔ "
             f"∃ z, SciCert.Statistics.AffineFeasibility.Fits {dimension} w.prior z ∧ w.targetProbe.age.value z = t")
    projection_proof = f",{AGE}.exact_of_projected w ageBox epochBounds priorAgeTree (epochClock{i} w hw).2.2" if projected else ""
    if dated and not witness:
        interpretation = (f"∀ w : {world}, {T}.source{i} fit docs = some w → ({dates}) ∧ ({age_range})"
                          + (f" ∧ ({exact})" if projected else ""))
        lines.extend([f"theorem originalEpoch{i} : {interpretation.replace('fit docs',AT)} := by",
                      f"  intro w hw; exact ⟨epochClock{i} w hw,ageContains{i} w hw{projection_proof}⟩"])
        _audit(lines, audits, f"originalEpoch{i}")
        return interpretation, f"originalEpoch{i}"
    predicate = (f"∀ z Y, {HIT}.OriginalPaths w true z Y → ∃ t, "
                 f"{HIT}.FirstHit w {T}.window {T}.above {T}.threshold Y t ∧ t ≤ (epochBounds.1 : ℝ)")
    lines.extend([f"theorem earlyHit{i} {checked} : {predicate} := by", "  intro z Y path",
                  f"  have fitted := ({T}.originalPaths{i} w hw z Y).mpr path"])
    if active:
        admit = f"{guarded.passage.worlds.WINDOW}.admitted w {T}.window = true ∧ (w.states.get w.targetProbe.state).name = {joint._string(target)}"
        mesh = (f"{HIT}.rowsOK w {T}.window {T}.above {T}.threshold {T}.rows{j} = true ∧ "
                f"{guarded.passage.ORIGINALS}.checkedEndpoints w {T}.rows{j} {T}.points{j} = true")
        lines.extend([f"  have m : ({admit}) ∧ ({mesh}) := by simpa [hw] using {T}.meshChecked{i}",
                      f"  have bounds := {guarded.passage.ORIGINALS}.endpoints_sound w {T}.rows{j} {T}.points{j} m.2.2",
                      f"  have s := {HIT}.world_sound w {T}.window {T}.above {T}.threshold true {T}.rows{j} m.1.1 m.2.1 bounds",
                      f"  obtain ⟨t,ht,h⟩ := s.hitBy hitBy{j} registeredRoot{j}.1 z Y fitted",
                      f"  exact ⟨t,ht,h.trans (by exact_mod_cast registeredRoot{j}.2)⟩"])
    else:
        lines.append(f"  exact ({T}.emptyFit{i} w hw ⟨z,Y,fitted⟩).elim")
    _audit(lines, audits, f"earlyHit{i}")
    if dated:
        interpretation = (f"∀ w : {world}, {T}.source{i} fit docs = some w → ({dates}) ∧ ({age_range}) ∧ ({predicate})"
                          + (f" ∧ ({exact})" if projected else ""))
        lines.extend([f"theorem originalEpoch{i} : {interpretation.replace('fit docs',AT)} := by",
                      f"  intro w hw; exact ⟨epochClock{i} w hw,ageContains{i} w hw,earlyHit{i} w hw{projection_proof}⟩"])
        _audit(lines, audits, f"originalEpoch{i}")
        return interpretation, f"originalEpoch{i}"
    inside = "SciCert.UQ.ProxyCalibration.inside"
    declared = (f"∀ z, SciCert.Statistics.AffineFeasibility.Fits {dimension} w.prior z → ∀ e ∈ entries, "
                f"{inside} e.date (w.targetProbe.age.value z)")
    interpretation = (f"∀ w : {world}, {T}.source{i} fit docs = some w → "
                      f"({dates}) ∧ ({age_range}) ∧ ({predicate}) ∧ ({declared})" + (f" ∧ ({exact})" if projected else ""))
    lines.extend([f"theorem originalEpoch{i} : {interpretation.replace('fit docs',AT)} := by",
                  f"  intro w hw; exact ⟨epochClock{i} w hw,ageContains{i} w hw,earlyHit{i} w hw,",
                  f"    {READER}.reading_dates w epochBounds entries (ageContains{i} w hw) declaredEpochDates{projection_proof}⟩"])
    _audit(lines, audits, f"originalEpoch{i}")
    return interpretation, f"originalEpoch{i}"


def _world(lines, audits, i, j, row, budget):
    p = f"(terminalState {AT} {i})"
    pair = f"(epochPair {AT} {i})"
    prefit = f"{T}.report{i}.fit"
    name = joint._string(row["fit_status"])
    lines.extend([f"def view{i} : {SENSOR}.View := ⟨{name},after{j}⟩",
                  f"theorem pairSound{i} : {MODULE}.PairSound {p} {pair} delta := by",
                  "  constructor", "  · rintro y ⟨w,hw,z,Y,path,terminal⟩",
                  f"    have hit := earlyHit{i} w hw z Y path", f"    rw [{T}.guardScale] at hit",
                  f"    obtain ⟨x,hx⟩ := {MODULE}.hit_epoch w {PARAMS} epochBounds (ageContains{i} w hw)",
                  f"      windowContainsEpoch.2.2 z Y path y terminal hit",
                  "    exact ⟨x,w,hw,z,Y,path,hx⟩", "  · rintro y x ⟨w,hw,z,Y,path,hx⟩",
                  f"    refine ⟨⟨w,hw,z,Y,path,{MODULE}.epoch_terminal w {PARAMS} z Y y x hx⟩,?_⟩",
                  f"    rw [← originalShift]; exact {MODULE}.epoch_shift w {PARAMS} epochBounds (ageContains{i} w hw) z Y path y x hx",
                  f"theorem prefitBound{i} : ∀ y, {p} y → {AFFINE}.covers y before{j} := by",
                  "  rintro y ⟨w,hw,z,Y,path,h⟩", f"  exact ({G}.worldTerminal{i} w hw z Y path y h).1",
                  f'theorem prefitOccupied{i} : {prefit} = "inhabited" → ∃ y, {p} y := by'])
    if row["prefit_status"] == "inhabited":
        lines.extend(["  intro _", f"  obtain ⟨w,hw,z,Y,y,path,h⟩ := {G}.inhabited{i}",
                      "  exact ⟨y,w,hw,z,Y,path,h⟩"])
    else:
        lines.append(f'  exact fun h => ((by decide +kernel : {prefit} ≠ "inhabited") h).elim')
    claim = f"{MODULE}.worldFit {prefit} before{j} after{j} guaranteedTerminal = view{i}.fit"
    facts = [_checked(lines, audits, f"worldFit{i}", claim)]
    semantics = f"{MODULE}.Sound (epochPair fit docs {i}) {SCALE} sensors view{i}.fit view{i}.regions"
    lines.extend([f"theorem worldSound{i} : {semantics.replace('fit docs',AT)} := by",
                  "  have ne : sensors ≠ [] := by intro h; have ok := originalSharedCalibration.2; simp [h] at ok",
                  f"  have h := {MODULE}.world_sound {p} {pair} delta {SCALE} sensors {prefit} before{j}",
                  f"    {T}.positiveScale ne epochBranches{j}.1 pairSound{i} prefitBound{i} prefitOccupied{i}",
                  f"  rw [jointIntervalsChecked,shiftedInverse.1,shiftedInverse.2,epochBranches{j}.2.1,worldFit{i}] at h",
                  "  exact h"])
    _audit(lines, audits, f"worldSound{i}")
    _audit(lines, audits, f"pairSound{i}")
    facts.extend([(semantics, f"worldSound{i}"), (f"{MODULE}.PairSound (terminalState fit docs {i}) (epochPair fit docs {i}) delta", f"pairSound{i}"),
                  obs._publication(lines, audits, str(i), f"view{i}.fit", f"view{i}.regions", row, budget, NAMESPACE)])
    return facts


def _dated_world(lines, audits, i, j, row, *, has_dates, preserve, witness, point_witness, excluded, refined, guard_limited, budget):
    pair = f"(epochPair {AT} {i})"
    p = f"(fun y => ∃ x, {pair} y x)"
    name = joint._string(row["fit_status"])
    lines.append(f"def view{i} : {SENSOR}.View := ⟨{name},after{j}⟩")
    semantics = f"{MODULE}.Sound (epochPair fit docs {i}) {SCALE} sensors view{i}.fit view{i}.regions"
    facts = []
    if not has_dates:
        empty = f"∀ y x, ¬ epochPair fit docs {i} y x"
        lines.extend([f"theorem emptyDates{i} : {empty.replace('fit docs',AT)} := by",
                      "  rintro y x ⟨w,hw,z,Y,path,paired,accepted⟩"])
        if guard_limited:
            lines.extend([f"  obtain ⟨b,h,_⟩ := guardDateBound{i} w hw z Y path y x paired accepted",
                          f"  simp [lawDates{j}] at h"])
        else:
            lines.append(f"  exact {dates.MODULE}.emptyDate_excludes dateWindowChecked (ageContains{i} w hw z path.1) accepted")
        _audit(lines, audits, f"emptyDates{i}")
        facts.append((empty, f"emptyDates{i}"))
        facts.append(_checked(lines, audits, f"worldFit{i}", f'view{i}.fit = "excluded" ∧ view{i}.regions = []'))
        lines.extend([f"theorem worldSound{i} : {semantics.replace('fit docs',AT)} := by",
                      f"  rw [worldFit{i}.1,worldFit{i}.2]",
                      f"  exact {MODULE}.empty_world_sound {pair} {SCALE} sensors emptyDates{i}"])
    else:
        prefit = f"{T}.report{i}.fit"
        used_prefit = prefit if preserve else '"unresolved"'
        delta, possible, guaranteed = ((f"lawShift{j}", f"lawPossible{j}", f"lawGuaranteed{j}") if guard_limited
                                       else ("delta", "possibleTerminal", "guaranteedTerminal"))
        age_bound = (f"lawAgeInside{i} w hw z Y path y x paired accepted" if guard_limited else
                     f"{dates.MODULE}.activeDate_inside activeDateWindow (ageContains{i} w hw z path.1) accepted")
        shift_step = "rw [same]" if guard_limited else "rw [same,← acquisitionShift]"
        policy = (f"(if admittedDates = some epochBounds ∧ ({HIT}.first {T}.rows{j} false).map "
                  f"(fun t => decide (t ≤ epochBounds.1)) = some true then {prefit} else \"unresolved\") = {used_prefit}")
        facts.append(_checked(lines, audits, f"datedOccupancyPolicy{i}", policy))
        lines.extend([f"theorem associatedDatePair{i} : ∀ y x, {pair} y x → {p} y ∧ "
                      f"SciCert.UQ.ProxyCalibration.inside {delta} (y-x) := by",
                      "  rintro y x ⟨w,hw,z,Y,path,paired,accepted⟩",
                      f"  have same := {MODULE}.epoch_difference w {PARAMS} z Y y x paired",
                      f"  have bounded := {age_bound}",
                      "  refine ⟨⟨x,w,hw,z,Y,path,paired,accepted⟩,?_⟩",
                      f"  {shift_step}; exact {MODULE}.shift_sound _ _ _ _ bounded",
                      f"theorem prefitBound{i} : ∀ y, {p} y → {AFFINE}.covers y before{j} := by",
                      "  rintro y ⟨x,w,hw,z,Y,path,paired,_⟩",
                      f"  exact epochTerminalBound{i} w hw z Y path y x paired",
                      f'theorem datePairWitness{i} : {used_prefit} = "inhabited" → ∃ y x, {pair} y x := by'])
        if witness:
            lines.extend(["  intro _", f"  obtain ⟨w,hw,z,Y,y,path,terminal⟩ := {G}.inhabited{i}",
                          f"  have hit := earlyHit{i} w hw z Y path", f"  rw [{T}.guardScale] at hit",
                          f"  obtain ⟨x,paired⟩ := {MODULE}.hit_epoch w {PARAMS} epochBounds (ageContains{i} w hw)",
                          "    windowContainsEpoch.2.2 z Y path y terminal hit",
                          f"  have prior := ageContains{i} w hw z path.1",
                          f"  have all := ({dates.MODULE}.dateWindow_iff epochBounds readingDates _).mp ⟨epochBounds,fullDateWindow,prior⟩",
                          "  exact ⟨y,x,w,hw,z,Y,path,paired,all.2⟩"])
        else:
            lines.append(f'  exact fun h => ((by decide +kernel : {used_prefit} ≠ "inhabited") h).elim')
        original_cover = f"({MEET} before{j} {possible})" if refined else f"after{j}"
        comparison = f"{MODULE}.worldFit {used_prefit} before{j} {original_cover} {guaranteed}"
        if excluded:
            rule = f'view{i}.fit = "excluded" ∧ view{i}.regions = []'
        elif point_witness:
            rule = f'{comparison} = "unresolved" ∧ view{i}.fit = "inhabited"'
        else:
            rule = f"{comparison} = view{i}.fit"
        facts.append(_checked(lines, audits, f"worldFit{i}", rule))
        reduction = f"worldFit{i}.1" if point_witness else f"worldFit{i}"
        lines.extend([f"theorem worldSound{i} : {semantics.replace('fit docs',AT)} := by",
                      "  have ne : sensors ≠ [] := by intro h; have ok := originalSharedCalibration.2; simp [h] at ok",
                      f"  have h := {MODULE}.restricted_world_sound {p} {pair} {delta} {SCALE} sensors {used_prefit} before{j}",
                      f"    {T}.positiveScale ne epochBranches{j}.1 associatedDatePair{i} prefitBound{i} datePairWitness{i}"])
        if excluded:
            lines.extend([f"  rw [worldFit{i}.1,worldFit{i}.2]", f"  exact h.with_empty originalDateConflict{i}"])
        else:
            filter_rule = "" if refined else f",epochBranches{j}.2.1"
            transports = f"activeLawTransport{j}.1,activeLawTransport{j}.2" if guard_limited else "activePossible,activeGuaranteed"
            lines.append(f"  rw [jointIntervalsChecked,{transports}{filter_rule},{reduction}] at h")
            if refined:
                lines.append(f"  have h := h.with_enclosure refinedTerminalBound{i}")
            if point_witness:
                lines.extend([f"  rw [worldFit{i}.2]", f"  exact h.with_occupied datedPointOccupied{i}"])
            else:
                lines.append("  exact h")
    _audit(lines, audits, f"worldSound{i}")
    facts.extend([(semantics, f"worldSound{i}"),
                  obs._publication(lines, audits, str(i), f"view{i}.fit", f"view{i}.regions", row, budget, NAMESPACE)])
    return facts


def _aggregate(lines, audits, finding, budget):
    indices = range(len(finding["worlds"]))
    items = joint._list(f"({i},view{i})" for i in indices)
    lines.extend([f"def roster : List (Nat × {SENSOR}.View) := {items}",
                  f"def fitStatus := {SENSOR}.rosterFit (roster.map Prod.snd)",
                  f"def terminalRegions := {SENSOR}.rosterRegions (roster.map Prod.snd)"])
    classification = f"fitStatus = {joint._string(finding['fit_status'])} ∧ {guarded.ORIGINALS}.kind fitStatus = {joint._string(finding['result_kind'])}"
    facts = [_checked(lines, audits, "rosterClassification", classification),
             obs._publication(lines, audits, "All", "fitStatus", "terminalRegions", finding, budget, NAMESPACE)]
    every = guarded.passage.flow.union._every([f"worldSound{i}" for i in indices])
    semantics = f"{MODULE}.Sound (fun y x => ∃ e ∈ roster, epochPair fit docs e.1 y x) {SCALE} sensors fitStatus terminalRegions"
    lines.extend([f"theorem jointEpochFit : {semantics.replace('fit docs',AT)} := by",
                  f"  apply {MODULE}.roster_sound roster (epochPair {AT}) {SCALE} sensors",
                  f"  have allRows : {guarded.passage.ORIGINALS}.Every (fun e : Nat × {SENSOR}.View =>",
                  f"      {MODULE}.Sound (epochPair {AT} e.1) {SCALE} sensors e.2.fit e.2.regions) roster := {every}",
                  f"  exact {guarded.passage.ORIGINALS}.every_mem allRows"])
    _audit(lines, audits, "jointEpochFit")
    return [*facts, (semantics, "jointEpochFit")]


def render_study(selected, request, adopted_digest, attachments, budget, *, decision=None):
    require(selected.category == "inference" and selected.profile == "measurement_inference.coupled_guarded_epoch"
            and type(request) is bytes and raw_digest(request) == adopted_digest, BINDING)
    material = {}
    finding = evidence.evaluate_source(selected.value, attachments, request, budget=budget, materials=material)
    if "diagnostic" in finding:
        d = finding["diagnostic"]
        raise VerificationError(d["code"], d["message"], d["path"])
    child = material["guarded_finding"]
    dated = finding["format"] in evidence.DATED_RESULTS
    guard_limited = finding["format"] == evidence.READOUT_RESULT
    require(finding["format"] in evidence.RESULTS, BINDING)
    extra = obs._inputs(finding, child, material, selected, request, adopted_digest, budget, result_format=finding["format"])
    code, audits, _, lock = guarded.render_evaluated(selected, material["guarded_request"], finding["guarded_request_sha256"],
                                                     attachments, budget, child, material)
    lines = SourceLines(budget.limits.bytes)
    if decision is not None:
        from . import coupled_guarded_epoch_decision_native as grading

        require(dated, grading.BINDING)
        lines.append(f"import {grading.MODULE}")
    lines.extend([f"import {READER}", f"import {dates.MODULE}", f"import {AGE}", code.rstrip("\n"), f"namespace {NAMESPACE}", "open SciCert.Wire",
                  "set_option maxRecDepth 50000", "set_option maxHeartbeats 18000000"])
    obs._capture(lines, audits, "request", request, NAMESPACE)
    obs._read_attachments(lines, audits, extra, attachments, budget, NAMESPACE)
    axes = material["child"]["nuisance_axes"]
    cert = material["epoch_age_projection"]
    proofs = _clock(lines, audits, finding, axes, cert, budget)
    proofs.extend(obs._registration(lines, audits, finding, attachments, budget, epoch=True, namespace=NAMESPACE))
    proofs.extend(obs._groups(lines, audits, finding, budget, epoch=True, namespace=NAMESPACE))
    proofs.extend(_sensor_bounds(lines, audits, finding, budget))
    laws = {}
    names = sorted(finding["worlds"])
    for name in names:
        pin = finding["worlds"][name]["dynamics"]
        laws.setdefault(pin, len(laws))
    point_witnesses = finding.get("acquisition_witness_by_law", {})
    exclusions = finding.get("acquisition_date_exclusions_by_law", {})
    refinements = finding.get("acquisition_date_refinements_by_law", {})
    certificates = material.get("epoch_date_certificates", {})
    require(type(point_witnesses) is dict and point_witnesses.keys() <= laws.keys(), BINDING)
    require(type(exclusions) is dict and type(refinements) is dict and
            (exclusions.keys() | refinements.keys()) == certificates.keys() and certificates.keys() <= laws.keys() and
            not (exclusions.keys() & (point_witnesses.keys() | refinements.keys())), BINDING)
    proofs.extend(_laws(lines, audits, finding, laws, certificates, budget))
    world = f"{guarded.passage.flow.ORIGINALS}.World {len(axes)}"
    _relations(lines, len(names), world, dated=dated)
    for i, name in enumerate(names):
        row = finding["worlds"][name]
        pin = row["dynamics"]
        active = row["prefit_status"] != "excluded"
        j = laws[pin]
        proofs.append(_paired_terminal_bound(lines, audits, i, j, world, len(axes),
                                             triggered_only=guard_limited))
        if dated:
            has_dates = dates.effective_window(finding, pin) is not None
            preserve = finding["admissible_epoch_age_bounds"] == finding["epoch_age_bounds"] and _early_root(finding, pin)
            witness = preserve and row["prefit_status"] == "inhabited"
            proofs.append(_early(lines, audits, i, j, len(axes), active, finding["target_state"], cert is not None,
                                 dated=True, witness=witness))
            if guard_limited:
                proofs.extend(_guard_date_bound(lines, audits, i, j, world, len(axes), finding["target_state"],
                                                has_fit=active, has_root=finding["earliest_possible_hit_by_law"][pin] is not None,
                                                has_dates=has_dates))
            point = point_witnesses.get(pin)
            if point is not None:
                local_hit = "guard_endpoint" in point
                require(has_dates and active and row["fit_status"] == "inhabited", BINDING)
                require(finding["format"] == evidence.READOUT_RESULT if local_hit else
                        point["hit_by"] == finding["guaranteed_hit_by_law"][pin], BINDING)
                proofs.extend(dates.point_witness(lines, audits, i, j, point, axes,
                                                 material["raw"][pin][3]["channels"], finding["target_state"],
                                                 budget, namespace=NAMESPACE, epoch=MODULE, params=PARAMS))
            excluded = pin in exclusions
            refined = pin in refinements
            if excluded or refined:
                require(has_dates and active and (row["fit_status"] == "excluded") == excluded, BINDING)
                proofs.extend(dates.condition_world(lines, audits, i, j, len(axes), budget, namespace=NAMESPACE,
                                                    epoch=MODULE, params=PARAMS, excluded=excluded, guard_limited=guard_limited))
            proofs.extend(_dated_world(lines, audits, i, j, row, has_dates=has_dates, preserve=preserve,
                                       witness=witness, point_witness=point is not None, excluded=excluded, refined=refined,
                                       guard_limited=guard_limited, budget=budget))
        else:
            require(active == (finding["guaranteed_hit_by_law"][pin] is not None), BINDING)
            proofs.append(_early(lines, audits, i, j, len(axes), active, finding["target_state"], cert is not None))
            proofs.extend(_world(lines, audits, i, j, row, budget))
    proofs.extend(_aggregate(lines, audits, finding, budget))
    proofs.extend(dates.emit(lines, audits, finding, laws, len(axes), budget, namespace=NAMESPACE, epoch=MODULE,
                             params=PARAMS, dated=dated))
    if finding["format"] == evidence.READOUT_RESULT:
        proofs.extend(readout.emit(lines, audits, finding, laws, len(axes), budget, namespace=NAMESPACE,
                                  epoch=MODULE, params=PARAMS))
        proofs.extend(exact.emit(lines, audits, finding, laws, budget, namespace=NAMESPACE, epoch=MODULE))
        proofs.extend(conflict.emit(lines, audits, finding, laws, axes, material["raw"], budget,
                                    namespace=NAMESPACE, epoch=MODULE, params=PARAMS))
    if decision is not None:
        proofs.append(grading.render(lines, audits, decision, finding, budget))
    obs._finish(lines, audits, finding, child, proofs, _marker(finding, budget), request_fn="epochGuardedRequest",
                namespace=NAMESPACE, original_theorem=ORIGINAL_THEOREM, bind_request=decision is not None)
    return lines.source(), audits, finding, lock


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock,
                     decision=None):
    require(finding["format"] in evidence.RESULTS and finding["request_sha256"] == adopted_digest, BINDING)
    dated = finding["format"] in evidence.DATED_RESULTS
    checked = set(audits)
    point_witnesses = finding.get("acquisition_witness_by_law", {})
    exclusions = finding.get("acquisition_date_exclusions_by_law", {})
    refinements = finding.get("acquisition_date_refinements_by_law", {})
    isolated_witnesses = finding.get("individual_epoch_witnesses", {})
    claims = guarded.guarded_claims(obs._guarded_fields(finding), checked, finding["guarded_finding_sha256"])
    claims.update(chain_claims(finding, checked))
    claims.update(point_guard_claims(finding, checked))
    claims.update(post_reset_claims(finding, checked))
    exact_claims = exact_projection_claims(finding, checked)
    claims.update(exact_claims)
    conflict_claims = reading_conflict_claims(finding, checked)
    claims.update(conflict_claims)
    required = [ORIGINAL_THEOREM, _marker(finding, budget), "originalAgeForm", "epochAgeValid", "publishedMeasurements",
                "guardedRequest", "admittedRegistration", "originalGroups", "originalSharedCalibration", "jointMeaning",
                "individualCalibration", "sharedGroupValues", "jointIntervalsChecked", "rosterClassification", "jointEpochFit",
                "dateWindowChecked" if dated else "declaredEpochDates", "originalShift", "shiftedInverse", "windowContainsEpoch", "publishedAll",
                "publishedJointClock", "conditionedAcquisitionDates", "dateLocationAll", "publishedDatesAll"]
    require((f"{NAMESPACE}.attainedAcquisitionDate" in checked) == (finding["fit_status"] == "inhabited"), BINDING)
    for i, (_, row) in enumerate(sorted(finding["worlds"].items())):
        required.extend(f"{stem}{i}" for stem in ("worldFit", "worldSound", "published", "originalEpoch",
                                                  "originalClock", "dateBound", "dateLocation",
                                                  "publishedDates", "acquiredFit", "jointAcquisitionSupport", "epochTerminalBound"))
        if dated:
            stem = "emptyDates" if dates.effective_window(finding, row["dynamics"]) is None else "datedOccupancyPolicy"
            required.append(f"{stem}{i}")
            has_point = row["dynamics"] in point_witnesses
            require((f"{NAMESPACE}.conditionedDateWitness{i}" in checked) == has_point, BINDING)
            if has_point:
                required.extend(f"{stem}{i}" for stem in ("conditionedDateWitness", "datedPointOccupied",
                                                          "pointFitsOriginal", "pointClock", "pointReadings"))
            has_exclusion = row["dynamics"] in exclusions
            has_refinement = row["dynamics"] in refinements
            require((f"{NAMESPACE}.originalDateConflict{i}" in checked) == has_exclusion, BINDING)
            require((f"{NAMESPACE}.refinedTerminalBound{i}" in checked) == has_refinement, BINDING)
            if has_exclusion or has_refinement:
                required.extend((f"datedProjectionTreesChecked{i}", f"conditionedDateAt{i}"))
            if has_exclusion:
                required.append(f"originalDateConflict{i}")
            if has_refinement:
                required.append(f"refinedTerminalBound{i}")
        else:
            required.extend((f"earlyHit{i}", f"pairSound{i}"))
    required.extend(f"groupEvidence{i}" for i in range(len(finding["calibration_groups"])))
    for j in range(len(finding["branches_by_law"])):
        required.extend((f"epochBranches{j}", f"registeredRoot{j}", f"originalDateRegions{j}",
                         f"publishedJointTerminalCover{j}"))
    if exclusions or refinements:
        laws = tuple(dict.fromkeys(finding["worlds"][name]["dynamics"] for name in sorted(finding["worlds"])))
        required.extend(f"testedDatesReplayed{laws.index(pin)}" for pin in exclusions.keys() | refinements.keys())
    if finding["format"] == evidence.READOUT_RESULT:
        required.extend(readout.required_audits(finding))
        claims[readout.CLAIM] = True
    require(all(f"{NAMESPACE}.{s}" in checked for s in required), BINDING)
    modules, methods, helpers = obs.observation_dependencies(claims)
    modules.extend([MODULE, AGE, dates.MODULE])
    methods.extend(MODULE + "." + s for s in ("shift_sound", "age_bounds", "hit_epoch", "epoch_terminal", "epoch_shift",
                                              "possible_sound", "observation_enclosed", "guaranteed_sound", "world_sound",
                                              "roster_sound", "Sound.published"))
    methods.extend([READER + ".reading_dates", AGE + ".sound", AGE + ".exact_of_projected"])
    methods.extend(dates.METHODS)
    if dated:
        methods.extend(MODULE + "." + s for s in ("epoch_difference", "restricted_world_sound", "empty_world_sound"))
        methods.extend(dates.MODULE + "." + s for s in ("dateWindow_iff", "activeDate_inside", "emptyDate_excludes", "joint_support_at"))
        if point_witnesses:
            methods.extend([*dates.WITNESS_METHODS, MODULE + ".hit_epoch_at", MODULE + ".Sound.with_occupied"])
        if exclusions or refinements:
            methods.extend(dates.PROJECTION_METHODS)
            helpers.extend([Path(dates.projection.__file__), Path(evidence.project_branches.__code__.co_filename)])
        if exclusions:
            methods.append(MODULE + ".Sound.with_empty")
        if refinements:
            methods.append(MODULE + ".Sound.with_enclosure")
    helpers.extend([Path(__file__), Path(dates.__file__), Path(evidence.__file__), Path(evidence.affine_projection.__file__),
                    Path(evidence.affine_worlds.__file__), Path(guarded.passage.worlds.projection.__file__)])
    if finding["format"] == evidence.READOUT_RESULT:
        methods.extend((readout.METHOD, MODULE + ".triggered_enclosed", dates.MODULE + ".guardDateWindow_iff"))
        helpers.append(Path(readout.__file__))
        if exact_claims:
            methods.extend(exact.METHODS)
            helpers.append(Path(exact.__file__))
        if conflict_claims:
            helpers.append(Path(conflict.__file__))
        if isolated_witnesses:
            methods.extend((*dates.WITNESS_METHODS, MODULE + ".hit_epoch_at"))
    if claims.get("original_fitted_point_guards_kernel_checked") or any("guard_endpoint" in w for w in isolated_witnesses.values()):
        methods.extend((HIT + ".endpoint_hit", dates.MODULE + ".fitted_endpoint_hit"))
    decision_claims = {}
    if decision is not None:
        from . import coupled_guarded_epoch_decision_native as grading
        from . import coupled_guarded_decision_native as base_grading

        decision_claims = grading.receipt(decision, finding, checked, budget)
        modules.extend((base_grading.MODULE, grading.MODULE))
        methods.extend((*base_grading.METHODS, *grading.METHODS))
        helpers.extend([Path(grading.__file__), Path(grading.policy.__file__), Path(grading.policy.guarded.__file__)])
    native = check_owned_source(installation, list(dict.fromkeys(modules)), list(dict.fromkeys(methods)), audits, code,
                                proof_path, budget, helpers=helpers, source_limit=budget.limits.bytes)
    return {"format": FORMAT, "binding": binding, "source_sha256": raw_digest(source),
            "adopted_request_sha256": adopted_digest, "module_lock_sha256": lock, "finding": finding, "native": native,
            **{k: finding[k] for k in ("fit_request_sha256", "fit_finding_sha256", "passage_request_sha256",
                                       "passage_finding_sha256", "guarded_request_sha256", "guarded_finding_sha256")},
            **claims, **decision_claims, "original_epoch_observations_kernel_checked": True,
            "original_shared_acquisition_age_kernel_checked": True,
            **({"original_reading_date_intersection_kernel_checked": True} if dated else
               {"original_guaranteed_pre_epoch_hit_kernel_checked": True}),
            "original_joint_epoch_fit_kernel_checked": True,
            "original_conditioned_acquisition_age_kernel_checked": True,
            "original_joint_acquisition_support_kernel_checked": True,
            **({"original_fitted_acquisition_witnesses_kernel_checked": True} if point_witnesses else {}),
            **({"original_fitted_acquisition_exclusions_kernel_checked": True} if exclusions else {}),
            **({"original_fitted_acquisition_refinements_kernel_checked": True} if refinements else {}),
            "original_conditioned_terminal_regions_kernel_checked": True, "source_binding": "host scientific language admission",
            "digest_computation": "host SHA-256", "empirical_qualification_established": False}
