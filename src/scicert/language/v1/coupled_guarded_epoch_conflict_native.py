"""Check separate occupancy and joint exclusion for original acquisition readings."""
from scicert.core.errors import require
from scicert.evidence import coupled_guarded_epoch as evidence

from . import coupled_guarded_epoch_dates_native as dates
from . import coupled_guarded_observations_native as obs


CLAIM = "original_epoch_reading_conflict_kernel_checked"
BINDING = "GUARDED_EPOCH_READING_CONFLICT_BINDING"


def _data(finding):
    status = finding["reading_conflict_status"]
    witnesses = finding["individual_epoch_witnesses"]
    require(type(witnesses) is dict and status in ("compatible", "unresolved", evidence.INDIVIDUAL_CONFLICT), BINDING)
    require((status == "compatible") == (finding["fit_status"] == "inhabited"), BINDING)
    if status == evidence.INDIVIDUAL_CONFLICT:
        require(finding["fit_status"] == "excluded" and len(witnesses) >= 2
                and witnesses.keys() == finding["observations"].keys(), BINDING)
    else:
        require(not witnesses, BINDING)
    return status, witnesses


def _reading(lines, audits, k, name, reading, i, j, witness, axes, material, target, budget, namespace, epoch, params):
    module = f"IsolatedReading{k}"
    inner = f"{namespace}.{module}"
    support = "SciCert.UQ.ProxyCalibration.inside"
    lines.extend([
        f"namespace {module}",
        f"def entry : {obs.READER}.Entry := entries.get ⟨{k}, by decide +kernel⟩",
        f"def sensors : List {obs.MODULE}.Sensor := [entry.sensor]",
        "def readingDates : List (ℚ × ℚ) := [entry.date]",
        f"def datesAccept (a : ℝ) := ∀ d ∈ readingDates, {support} d a",
        f"def dateWindow := {dates.MODULE}.dateWindow epochBounds readingDates",
        "def acquisitionBounds := dateWindow.getD epochBounds",
        f"def jointIntervals : List (ℚ × ℚ) := {obs._bands(reading['epoch_preimage'], budget)}",
    ])
    name_eq = f"entry.sensor.name = {obs.joint._string(name)}"
    obs._checked(lines, audits, "originalReadingIdentity", name_eq, inner)
    obs._checked(lines, audits, "activeDateWindow", "dateWindow = some acquisitionBounds", inner)
    obs._checked(lines, audits, "isolatedInverse", f"{obs.MODULE}.joint {obs.SCALE} sensors = jointIntervals", inner)
    lines.extend([
        f"theorem jointMeaning (x : ℝ) : {obs.AFFINE}.covers x jointIntervals ↔ {obs.MODULE}.AllReadings {obs.SCALE} sensors x := by",
        "  rw [← isolatedInverse]",
        f"  exact {obs.MODULE}.joint_iff _ _ {obs.T}.positiveScale sensors (by decide +kernel) (by simp [sensors]) x",
    ])
    point_facts = dates.point_witness(
        lines, audits, i, j, witness, axes, material, target, budget,
        namespace=inner, epoch=epoch, params=params, isolated=True)
    meaning, proof = point_facts[-1]
    lines.extend([
        f"def Result (fit : Value) (docs : {obs.CHILD}.Materials) : Prop := ({name_eq}) ∧ ({meaning})",
        f"theorem originalIsolatedWitness : Result {obs.AT} := ⟨originalReadingIdentity,{proof}⟩",
        "#print axioms originalIsolatedWitness",
        f"end {module}",
    ])
    audits.append(f"{inner}.originalIsolatedWitness")
    return (f"{module}.Result fit docs", f"{module}.originalIsolatedWitness")


def emit(lines, audits, finding, laws, axes, material, budget, *, namespace, epoch, params):
    status, witnesses = _data(finding)
    if status == "unresolved":
        return []
    post = f"{epoch}.Post (fun y x => ∃ e ∈ roster, epochPair fit docs e.1 y x) {obs.SCALE} sensors y"
    if status == "compatible":
        statement = f"∃ y, {post}"
        proof = "jointEpochFit.inhabited (by decide +kernel)"
    else:
        world_indices = {name: i for i, name in enumerate(sorted(finding["worlds"]))}
        readings = list(sorted(witnesses))
        original_names = obs.joint._list(obs.joint._string(name) for name in readings)
        coverage = f"entries.map (fun e => e.sensor.name) = {original_names}"
        obs._checked(lines, audits, "isolatedReadingRoster", coverage, namespace)
        facts = []
        for k, name in enumerate(readings):
            budget.tick()
            record = witnesses[name]
            require(type(record) is dict and record.get("world") in world_indices, BINDING)
            world = record["world"]
            pin = finding["worlds"][world]["dynamics"]
            witness = {key: value for key, value in record.items() if key != "world"}
            require("guard_endpoint" in witness or
                    witness.get("hit_by") == finding["guaranteed_hit_by_law"][pin], BINDING)
            facts.append(_reading(lines, audits, k, name, finding["observations"][name], world_indices[world], laws[pin],
                                  witness, axes, material[pin][3]["channels"], finding["target_state"], budget,
                                  namespace, epoch, params))
        statement = " ∧ ".join(f"({stmt})" for stmt in [coverage, *(claim for claim, _ in facts), f"∀ y, ¬ {post}"])
        terms = ",".join(["isolatedReadingRoster", *(term for _, term in facts), "jointEpochFit.empty (by decide +kernel)"])
        proof = f"⟨{terms}⟩"
    label = "originalEpochReadingConflict"
    lines.append(f"theorem {label} : {statement.replace('fit docs', obs.AT)} := {proof}")
    obs._audit(lines, audits, label, namespace)
    return [(statement, label)]


def claims(finding, audits, namespace):
    status, witnesses = _data(finding)
    require((f"{namespace}.originalEpochReadingConflict" in audits) == (status != "unresolved"), BINDING)
    if status == "unresolved":
        return {}
    if witnesses:
        require(f"{namespace}.isolatedReadingRoster" in audits, BINDING)
        names = ("originalReadingIdentity", "activeDateWindow", "isolatedInverse", "originalIsolatedWitness")
        require(all(f"{namespace}.IsolatedReading{i}.{name}" in audits
                    for i in range(len(witnesses)) for name in names), BINDING)
    return {CLAIM: True}
