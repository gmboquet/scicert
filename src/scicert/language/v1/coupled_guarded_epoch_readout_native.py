"""Bind the acquisition-state enclosure to the state sampled by the original instruments."""
from scicert.core.errors import require

from . import coupled_guarded_epoch_dates_native as dates
from . import coupled_guarded_observations_native as obs


CLAIM = "original_conditioned_acquisition_state_kernel_checked"
METHOD = dates.MODULE + ".readout_sound"
BINDING = "GUARDED_EPOCH_ACQUISITION_STATE_BINDING"


def _publication(lines, audits, suffix, fit, regions, actual, bound, row, budget, namespace):
    return [
        dates._published(lines, audits, suffix, fit, regions, row, budget, namespace,
                         projection="acquisition_state", name="publishedReadouts"),
        dates._location(lines, audits, suffix, fit, regions, actual, bound, namespace, name="readoutLocation"),
    ]


def emit(lines, audits, finding, laws, dimension, budget, *, namespace, epoch, params):
    wire = finding["acquisition_state_regions_by_law"]
    require(type(wire) is dict and wire.keys() == laws.keys(), BINDING)
    t, g, aff, at, sensors = obs.T, obs.G, obs.AFFINE, obs.AT, obs.MODULE
    original = obs.guarded.passage.ORIGINALS
    world = f"{obs.guarded.passage.flow.ORIGINALS}.World {dimension}"
    names = sorted(finding["worlds"])
    proofs = []
    for pin, j in laws.items():
        bands = obs._bands(wire[pin], budget)
        lines.append(f"def readoutRegions{j} : List (ℚ × ℚ) := {bands}")
        label = f"originalReadoutRegions{j}"
        prop = (f"{dates.MODULE}.readoutRegions {t}.window.upper {g}.responseLaw.rate dateRegions{j} after{j} "
                f"jointIntervals = readoutRegions{j}")
        obs._checked(lines, audits, label, prop, namespace)
        proofs.append((prop, label))
    lines.append(f"def acquiredState (fit : Value) (docs : {obs.CHILD}.Materials) : Nat → ℝ → Prop")
    for i in range(len(names)):
        lines.append(f"  | {i}, x => ∃ w : {world}, {t}.source{i} fit docs = some w ∧ ∃ z Y y, "
                     f"{obs.guarded.HIT}.OriginalPaths w true z Y ∧ {epoch}.AtEpoch w {params} z Y y x ∧ "
                     f"datesAccept (w.targetProbe.age.value z) ∧ {sensors}.AllReadings {obs.SCALE} sensors x")
    lines.append("  | _, _ => False")
    for i, name in enumerate(names):
        row = finding["worlds"][name]
        j = laws[row["dynamics"]]
        region = f"readoutRegions{j}"
        lines.append(f"def readoutView{i} : {sensors}.View := ⟨view{i}.fit,{region}⟩")
        actual = f"acquiredState fit docs {i} x"
        claim = f"∀ x, {actual} → {aff}.covers x {region}"
        label = f"readoutBound{i}"
        lines.extend([
            f"theorem {label} : {claim.replace('fit docs',at)} := by",
            "  rintro x ⟨w,hw,z,Y,y,path,pair,admitted,accepted⟩",
            f"  have date := dateBound{i} (w.targetProbe.age.value z) ⟨y,w,hw,z,Y,x,path,pair,admitted,accepted,rfl⟩",
            f"  have terminal := worldSound{i}.enclosed y ⟨x,⟨w,hw,z,Y,path,pair,admitted⟩,accepted⟩",
            f"  rw [← originalReadoutRegions{j}]",
            f"  exact {dates.MODULE}.readout_sound {t}.window.upper {g}.responseLaw.rate dateRegions{j} after{j} jointIntervals",
            f"    (w.targetProbe.age.value z) y x date terminal ((jointMeaning x).mpr accepted)",
            f"    ({epoch}.epoch_difference w {params} z Y y x pair)",
        ])
        obs._audit(lines, audits, label, namespace)
        proofs.append((claim, label))
        proofs.extend(_publication(lines, audits, str(i), f"view{i}.fit", region,
                                   f"acquiredState fit docs {i} a", label, row, budget, namespace))
    every = obs.guarded.passage.flow.union._every([f"readoutBound{i}" for i in range(len(names))])
    items = obs.joint._list(f"({i},readoutView{i})" for i in range(len(names)))
    lines.extend([f"def readoutRoster : List (Nat × {sensors}.View) := {items}",
                  f"def allReadouts := {sensors}.rosterRegions (readoutRoster.map Prod.snd)"])
    claim = f"∀ x, (∃ e ∈ readoutRoster, acquiredState fit docs e.1 x) → {aff}.covers x allReadouts"
    lines.extend([
        f"theorem conditionedAcquisitionState : {claim.replace('fit docs',at)} := by",
        f"  have each : {original}.Every (fun e : Nat × {sensors}.View => "
        f"∀ x, acquiredState {at} e.1 x → {aff}.covers x e.2.regions) readoutRoster := {every}",
        "  rintro x ⟨e,mem,history⟩",
        f"  exact {dates.MODULE}.roster_enclosed (readoutRoster.map Prod.snd) e.2 (List.mem_map.mpr ⟨e,mem,rfl⟩) x"
        f"    (({original}.every_mem each e mem) x history)",
    ])
    obs._audit(lines, audits, "conditionedAcquisitionState", namespace)
    proofs.append((claim, "conditionedAcquisitionState"))
    proofs.extend(_publication(lines, audits, "All", "fitStatus", "allReadouts",
                               "(∃ e ∈ readoutRoster, acquiredState fit docs e.1 a)", "conditionedAcquisitionState",
                               finding, budget, namespace))
    if finding["fit_status"] == "inhabited":
        i = next(i for i, name in enumerate(names) if finding["worlds"][name]["fit_status"] == "inhabited")
        claim = "∃ e ∈ readoutRoster, ∃ x, acquiredState fit docs e.1 x"
        member = obs.guarded.passage.mean.worlds.brackets._member(i)
        lines.extend([
            f"theorem attainedAcquisitionState : {claim.replace('fit docs',at)} := by",
            f"  obtain ⟨y,x,⟨w,hw,z,Y,path,paired,admitted⟩,accepted⟩ := worldSound{i}.inhabited (by decide +kernel)",
            f"  exact ⟨({i},readoutView{i}),{member},x,w,hw,z,Y,y,path,paired,admitted,accepted⟩",
        ])
        obs._audit(lines, audits, "attainedAcquisitionState", namespace)
        proofs.append((claim, "attainedAcquisitionState"))
    return proofs


def required_audits(finding):
    names = ["conditionedAcquisitionState", "readoutLocationAll", "publishedReadoutsAll"]
    if finding["fit_status"] == "inhabited":
        names.append("attainedAcquisitionState")
    names.extend(f"originalReadoutRegions{j}" for j in range(len(finding["branches_by_law"])))
    names.extend(f"{stem}{i}" for i in range(len(finding["worlds"]))
                 for stem in ("readoutBound", "readoutLocation", "publishedReadouts"))
    return names
