"""Bind both geological event clocks and the replayed order integral to each archive's originals."""
from scicert.core.codec import decode
from scicert.core.errors import require
from scicert.core.lean_source import kernel_decision
from scicert.evidence import affine_feasibility_native as feasibility, joint_chronology

from . import joint_identification_native as joint


MODULE = "SciCert.UQ.StratigraphicPosteriorClock"
METHODS = (MODULE + ".original_events", MODULE + ".clock_meaning")
ORIGINALS = "SciCert.UQ.StratigraphicPosteriorOriginals"


def _event(location, sections, budget):
    intercept, coefficient = joint_chronology._age(location, sections)
    place = ",".join((joint._string(location["id"]), joint._string(location["section"]),
                      feasibility._rational(location["depth"], budget), joint._string(location["side"]),
                      joint._string(location["family"])))
    return f"⟨⟨{place}⟩,({feasibility._rational(intercept, budget)},{feasibility._rational(coefficient, budget)})⟩"


def emit(lines, audits, finding, budget, original, namespace):
    """Emit closed registration checks and per-archive real-integral theorems.

    The caller has already emitted requestValue, originalFlow and recovered.
    Return proved obligations for its existential theorem over the input bytes.
    """
    def checked(name, proposition):
        lines.extend([f"theorem {name} : {proposition} := " +
                      kernel_decision(proposition, "STRATIGRAPHIC_POSTERIOR_CLOCK"),
                      f"#print axioms {name}"])
        audits.append(f"{namespace}.{name}")
        return name, proposition

    order = finding.get("temporal_order")
    if order is None:
        claim = f"({ORIGINALS}.readRequest requestValue true).map (·.order) = some none"
        return [checked("originalNoEventOrder", claim)]

    first, second = order["first"], order["second"]
    if "heldout_validation" in finding:
        later = finding["heldout_validation"]["temporal_order"]
        require((first, second) == (later["first"], later["second"]), "STRATIGRAPHIC_POSTERIOR_CLOCK")
    chronology = decode(original(finding["chronology"]), joint_chronology.LIMITS)
    model = decode(original(chronology["model"]), joint_chronology.LIMITS)
    _, sections = joint_chronology._model(model)
    locations = {e["id"]: joint_chronology._location(e) for e in chronology["events"]}
    archives = finding["archives"]
    axis = model["deposition_parameter"]
    require(archives.keys() == sections.keys() and first != second and first in locations and second in locations
            and finding["parameter_order"][1] == axis, "STRATIGRAPHIC_POSTERIOR_CLOCK")
    roster = joint._list(joint._string(name) for name in sorted(archives))
    sorted_names = "(fun s => (s.archives.map (·.name)).mergeSort (fun a b => a ≤ b))"
    claim = f"(originalFlow.map {sorted_names} = some {roster} ∧ recovered.map {sorted_names} = some {roster})"
    obligations = [checked("originalClockRoster", claim)]
    for index, (archive, report) in enumerate(sorted(archives.items())):
        budget.tick()
        axes = report["nuisance_axes"]
        require(len(axes) == 2 and axis in axes, "STRATIGRAPHIC_POSTERIOR_CLOCK")
        clock = f"archiveClock{index}"
        record = (joint._string(archive), joint._string(axis), str(axes.index(axis)),
                  _event(locations[first], sections[archive], budget), _event(locations[second], sections[archive], budget))
        lines.append(f"def {clock} : {MODULE}.Clock := ⟨{','.join(record)}⟩")
        registration = f"{MODULE}.Registered requestValue originalFlow recovered {clock}"
        checked(clock + "Registration", registration)
        source = clock + "OriginalEvents"
        lines.extend([f"theorem {source} : ∃ a, {MODULE}.sourceArchive originalFlow {clock} = some a ∧ "
                      f"{MODULE}.OriginalMatch a {clock} := {MODULE}.original_events {clock}Registration",
                      f"#print axioms {source}"])
        audits.append(f"{namespace}.{source}")
        name = clock + "Interpretation"
        claim = f"({registration} ∧ {MODULE}.Meaning {clock})"
        lines.extend([f"theorem {name} : {claim} := ⟨{clock}Registration,{MODULE}.clock_meaning {clock}⟩",
                      f"#print axioms {name}"])
        audits.append(f"{namespace}.{name}")
        obligations.append((name, claim))
    return obligations
