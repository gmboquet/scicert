"""Bind single-reading witnesses and joint conflict to the original guarded terminal trajectories."""
from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import require
from scicert.core.lean_source import kernel_decision
from . import coupled_guarded_response_native as guarded
from . import joint_identification_native as joint

MODULE = "SciCert.UQ.CoupledGuardedObservationConflict"
METHODS = [f"{MODULE}.{name}" for name in ("individual_sound", "classify_sound", "certify")]
NAMESPACE = "SciCertCoupledGuardedObservations"
BINDING = "COUPLED_GUARDED_OBSERVATIONS_NATIVE_BINDING"
VERDICTS = {
    "compatible": "compatible",
    "prefit-excluded": "prefitExcluded",
    "single-reading-incompatibility": "singleIncompatibility",
    "individually-attainable-jointly-incompatible": "individualConflict",
    "unresolved": "unresolved",
}


def _data(finding):
    rows = finding.get("individual_readings")
    verdict = finding.get("reading_conflict_status")
    require(type(rows) is dict and rows.keys() == finding["observations"].keys() and rows
            and type(verdict) is str and verdict in VERDICTS, BINDING)
    for reading in rows.values():
        require(type(reading) is dict and reading.keys() == {"fit_status", "witness_world"}
                and reading["fit_status"] in ("inhabited", "excluded", "unresolved"), BINDING)
        name = reading["witness_world"]
        require((type(name) is str and name in finding["worlds"]) if reading["fit_status"] == "inhabited"
                else name is None, BINDING)
    return rows, verdict


def _marker(rows, verdict):
    return "terminalReadingConflict_" + raw_digest(canonical({"individual_readings": rows,
                                                              "reading_conflict_status": verdict}))[7:]


def emit(lines, audits, finding, budget):
    rows, verdict = _data(finding)
    world_names = sorted(finding["worlds"])
    law_ids = {}
    bases = []
    for i, name in enumerate(world_names):
        budget.tick()
        pin = finding["worlds"][name]["dynamics"]
        j = law_ids.setdefault(pin, len(law_ids))
        bases.append(f"⟨{i},{joint._string(name)},{guarded.T}.report{i}.fit,before{j}⟩")
    pairs = []
    for name, reading in sorted(rows.items()):
        witness = "none" if reading["witness_world"] is None else "some " + joint._string(reading["witness_world"])
        pairs.append(f"({joint._string(name)},⟨{joint._string(reading['fit_status'])},{witness}⟩)")
    proof_scale = f"{guarded.T}.scale {guarded.T}.offset"
    lines.extend([f"def singleWorlds : List {MODULE}.Base := {joint._list(bases)}",
                  f"def individualReadings : {MODULE}.Reports := {joint._list(pairs)}",
                  f"def conflictVerdict : {MODULE}.Verdict := .{VERDICTS[verdict]}"])

    def audit(name):
        lines.append(f"#print axioms {name}")
        audits.append(f"{NAMESPACE}.{name}")

    facts = []
    for name, statement in (
            ("individualWorldRoster", f"singleWorlds.map {MODULE}.Base.name = {guarded.T}.registeredWorlds.map Prod.fst ∧ "
             f"singleWorlds.map {MODULE}.Base.index = roster.map Prod.fst ∧ {MODULE}.checkedBase singleWorlds = true"),
            ("individualReadingValues", f"{MODULE}.report singleWorlds {proof_scale} sensors = individualReadings"),
            ("terminalConflictClass", f"{MODULE}.preStatus singleWorlds = {joint._string(finding['prefit_status'])} ∧ "
             f"{MODULE}.classify ({MODULE}.preStatus singleWorlds) fitStatus individualReadings = conflictVerdict ∧ "
             f"conflictVerdict.label = {joint._string(verdict)}")):
        lines.append(f"theorem {name} : {statement} := " + kernel_decision(statement, BINDING))
        audit(name)
        facts.append((statement, name))
    every = guarded.passage.flow.union._every([f"⟨prefitBound{i},prefitInhabited{i}⟩" for i in range(len(world_names))])
    source = f"(physical {guarded.AT})"
    sound = f"{MODULE}.Sound singleWorlds (physical fit docs) {proof_scale} sensors individualReadings conflictVerdict"
    lines.extend([f"theorem originalTerminalReadingConflict : {sound.replace('(physical fit docs)', source)} := by",
                  f"  have parents : {guarded.passage.ORIGINALS}.Every ({MODULE}.BaseSound {source}) singleWorlds := {every}",
                  f"  have h := {MODULE}.certify singleWorlds {source} {proof_scale} {guarded.T}.positiveScale sensors roster",
                  f"    individualWorldRoster.2.1 individualWorldRoster.2.2 ({guarded.passage.ORIGINALS}.every_mem parents)",
                  "    fitStatus terminalRegions originalJointTerminalFit",
                  "  rw [individualReadingValues,terminalConflictClass.2.1] at h", "  exact h"])
    audit("originalTerminalReadingConflict")
    facts.append((sound, "originalTerminalReadingConflict"))
    marker = _marker(rows, verdict)
    meaning = f"{MODULE}.Meaning singleWorlds (physical fit docs) {proof_scale} sensors conflictVerdict"
    lines.append(f"theorem {marker} : {meaning.replace('(physical fit docs)', source)} := originalTerminalReadingConflict.classification")
    audit(marker)
    facts.append((meaning, marker))
    return facts


def claims(finding, audits):
    rows, verdict = _data(finding)
    markers = ("individualWorldRoster", "individualReadingValues", "terminalConflictClass",
               "originalTerminalReadingConflict", _marker(rows, verdict))
    checked = set(audits)
    require(all(f"{NAMESPACE}.{name}" in checked for name in markers), BINDING)
    return {"original_terminal_individual_readings_kernel_checked": True,
            "original_terminal_reading_conflict_kernel_checked": True}
