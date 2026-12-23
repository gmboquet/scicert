"""Reconstruct exact guarded-epoch projections from per-world physical occupancy."""
from scicert.core.errors import require
from scicert.evidence import coupled_guarded_epoch as evidence

from . import coupled_guarded_epoch_dates_native as dates
from . import coupled_guarded_observations_native as obs


METHODS = [dates.MODULE + ".singleton_attained", dates.MODULE + ".exact_points"]
FLAGS = {
    "acquisition_age": "original_exact_acquisition_age_set_kernel_checked",
    "acquisition_state": "original_exact_acquisition_state_set_kernel_checked",
    "terminal": "original_exact_terminal_state_set_kernel_checked",
}
_LABELS = {"acquisition_age": "AcquisitionAge", "acquisition_state": "AcquisitionState", "terminal": "TerminalState"}
_COVERS = {"acquisition_age": "allDates", "acquisition_state": "allReadouts", "terminal": "terminalRegions"}
_BOUNDS = {"acquisition_age": "conditionedAcquisitionDates", "acquisition_state": "conditionedAcquisitionState",
           "terminal": "jointEpochFit.enclosed"}
BINDING = "GUARDED_EPOCH_EXACT_PROJECTION_BINDING"


def _actual(prefix, epoch, fit, i=None):
    if prefix == "acquisition_age":
        return f"acquiredAt {fit} {i} x" if i is not None else f"∃ e ∈ dateRoster, acquiredAt {fit} e.1 x"
    if prefix == "acquisition_state":
        return f"acquiredState {fit} {i} x" if i is not None else f"∃ e ∈ readoutRoster, acquiredState {fit} e.1 x"
    paired = (f"epochPair {fit} {i}" if i is not None else
              f"(fun y x => ∃ e ∈ roster, epochPair {fit} e.1 y x)")
    return f"{epoch}.Post ({paired}) {obs.SCALE} sensors x"


def _occupied(lines, prefix, label, i, epoch):
    actual = _actual(prefix, epoch, obs.AT, i)
    if prefix == "acquisition_age":
        lines.append(f"  have occupied : ∃ x, {actual} := acquiredFit{i}.1 (by decide +kernel)")
    elif prefix == "acquisition_state":
        lines.extend([f"  have occupied : ∃ x, {actual} := by",
                      f"    obtain ⟨y,x,⟨w,hw,z,Y,path,paired,admitted⟩,accepted⟩ := worldSound{i}.inhabited (by decide +kernel)",
                      "    exact ⟨x,w,hw,z,Y,y,path,paired,admitted,accepted⟩"])
    else:
        lines.append(f"  have occupied : ∃ x, {actual} := worldSound{i}.inhabited (by decide +kernel)")
    lines.append(f"  have witness := {dates.MODULE}.singleton_attained (fun x => {actual}) {label} occupied")


def _point_witness(lines, audits, prefix, name, index, point, i, j, namespace, epoch, budget):
    q, label = f"{name}Value{index}", f"{name}Singleton{index}"
    lines.append(f"def {q} : ℚ := {obs.polygon._q(point,budget)}")
    regional = {"acquisition_age": f"dateRegions{j}", "acquisition_state": f"readoutRegions{j}", "terminal": f"after{j}"}[prefix]
    obs._checked(lines, audits, label, f"{regional} = [({q},{q})]", namespace)
    theorem = f"{name}Attained{index}"
    claim = f"(fun x : ℝ => {_actual(prefix, epoch, obs.AT)}) ({q} : ℝ)"
    lines.append(f"theorem {theorem} : {claim} := by")
    _occupied(lines, prefix, q, i, epoch)
    point_bound = {"acquisition_age": f"dateBound{i}", "acquisition_state": f"readoutBound{i}",
                   "terminal": f"worldSound{i}.enclosed"}[prefix]
    lines.append(f"    (fun x p => by rw [← {label}]; exact {point_bound} x p)")
    member = obs.guarded.passage.mean.worlds.brackets._member(i)
    if prefix == "acquisition_age":
        lines.append(f"  exact ⟨({i},dateView{i}),{member},witness⟩")
    elif prefix == "acquisition_state":
        lines.append(f"  exact ⟨({i},readoutView{i}),{member},witness⟩")
    else:
        lines.extend(["  obtain ⟨x,paired,accepted⟩ := witness",
                      f"  exact ⟨x,⟨({i},view{i}),{member},paired⟩,accepted⟩"])
    obs._audit(lines, audits, theorem, namespace)
    return q, theorem


def emit(lines, audits, finding, laws, budget, *, namespace, epoch):
    names = sorted(finding["worlds"])
    indices = {name: i for i, name in enumerate(names)}
    facts = []
    for prefix in evidence.EXACT_PROJECTIONS:
        value = finding[f"exact_{prefix}_regions"]
        if value is None:
            continue
        name = "exact" + _LABELS[prefix]
        require(value == ([] if finding["fit_status"] == "excluded" else finding[prefix + "_regions"]), BINDING)
        candidates = evidence.singleton_worlds(finding["worlds"], prefix)
        points, witnesses = [], []
        for k, (lo, hi) in enumerate(value):
            budget.tick()
            require(lo == hi and lo in candidates, BINDING)
            world = candidates[lo]
            j = laws[finding["worlds"][world]["dynamics"]]
            point, proof = _point_witness(lines, audits, prefix, name, k, lo, indices[world], j, namespace, epoch, budget)
            points.append(point)
            witnesses.append(proof)
        point_list = f"{name}Points"
        intervals = f"{name}Regions"
        lines.extend([f"def {point_list} : List ℚ := {obs.joint._list(points)}",
                      f"def {intervals} : List (ℚ × ℚ) := {point_list}.map (fun q => (q,q))"])
        known = f"{name}Cover"
        obs._checked(lines, audits, known, f"{_COVERS[prefix]} = {intervals}", namespace)
        actual = _actual(prefix, epoch, "fit docs")
        claim = f"∀ x, ({actual}) ↔ {obs.AFFINE}.covers x {intervals}"
        instantiated = _actual(prefix, epoch, obs.AT)
        original = obs.guarded.passage.ORIGINALS
        every = obs.guarded.passage.flow.union._every(witnesses)
        lines.extend([f"theorem {name} : {claim.replace('fit docs',obs.AT)} := by",
                      f"  let physical : ℝ → Prop := fun x => {instantiated}",
                      f"  have witnessed : {original}.Every (fun q : ℚ => physical (q : ℝ)) {point_list} := {every}",
                      f"  exact {dates.MODULE}.exact_points physical {point_list} {_COVERS[prefix]} {known}",
                      f"    {_BOUNDS[prefix]} ({original}.every_mem witnessed)"])
        obs._audit(lines, audits, name, namespace)
        facts.append((claim, name))
    return facts


def claims(finding, audits, namespace):
    result = {}
    for prefix, flag in FLAGS.items():
        value = finding[f"exact_{prefix}_regions"]
        require(value is None or type(value) is list, BINDING)
        name = "exact" + _LABELS[prefix]
        require((f"{namespace}.{name}" in audits) == (value is not None), BINDING)
        if value is not None:
            required = [f"{name}Cover"]
            required.extend(f"{name}{stem}{i}" for i in range(len(value)) for stem in ("Singleton", "Attained"))
            require(all(f"{namespace}.{theorem}" in audits for theorem in required), BINDING)
            result[flag] = True
    return result
