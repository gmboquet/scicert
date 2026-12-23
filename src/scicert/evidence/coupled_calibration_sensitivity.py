"""Admission and attainable target bounds for alternative calibrations of one coupled study."""
from ..core.errors import VerificationError, require
from ..core.measures import unit
from ..numerics import closed_intervals, coupled_history, proxy_calibration
from . import affine_worlds
from .calibrated_history_sensitivity import _Bounds


def admit(models, originals, budget):
    _, _, study = next(iter(models.values()))
    ref, target_kind, observations, bounds, _, laws = study
    calibrations = (registered[4] for _, _, registered in models.values())
    return admit_calibrations(ref, target_kind, observations, bounds, laws, calibrations, originals, budget)


def admit_calibrations(ref, target_kind, observations, bounds, laws, calibrations, originals, budget):
    """Check all registered physical laws, probes and calibration units before fitting a mesh."""
    axes = tuple(bounds)
    rows = affine_worlds._prior(ref, bounds, axes)
    require("point" in affine_worlds._solve(rows, len(axes), budget), "FINITE_WORLD_EMPTY_PRIOR")
    probes = {None: ref["probes"]["target"], **ref["probes"]["channels"]}
    ages = {name: obs[0] for name, obs in observations.items()}
    input_types = {name: set() for name in observations}
    for pin in sorted(laws):
        law = originals.document(pin)
        start, end, _, states, kinds, *_ = coupled_history._read(law, axes, budget)
        # Probe admission uses the registered horizon. The step indices it computes here are discarded.
        readers = coupled_history._probes(law, bounds, tuple(bounds.values()), probes, ages, states, start, end,
                                          budget.fraction(end - start), 1, budget)
        require(kinds[readers[None].state] == target_kind, "FINITE_WORLD_TARGET_UNIT")
        for name in observations:
            input_types[name].add(kinds[readers[name].state])

    output_types = {name: unit(channel["unit"], budget)[0] for name, channel in ref["channels"].items()}
    checked = {}
    for curve_docs in calibrations:
        for name, (pin, doc) in sorted(curve_docs.items()):
            if (name, pin) in checked:
                continue
            channel, probe = ref["channels"][name], probes[name]
            curve = None
            for kind in sorted(input_types[name]):
                try:
                    curve = proxy_calibration.read_curve(
                        doc, state=probe["state"], quantity=channel["quantity"], support=channel["support"],
                        time_datum=probe["time_datum"], input_kind=kind, output_kind=output_types[name], budget=budget)
                except VerificationError as error:
                    # The child reports missing stage coverage. Still admit the other original curves.
                    if error.code != "UNRESOLVED_OBLIGATION":
                        raise
                    curve = None
            checked[name, pin] = curve
    return checked


def representation_equivalences(models, admitted, budget):
    """Find differently registered wrappers with the same complete canonical transfers."""
    if len(models) < 2:
        return []
    transfers = {
        key: (curve.discrepancy, curve.reduced_knots(budget))
        for key, curve in admitted.items() if curve is not None
    }
    anchors, equivalents = {}, []
    for wrapper, (_, _, study) in sorted(models.items()):
        curves = study[4]
        names = sorted(curves)
        budget.tick(1 + len(names))
        keys = [(name, curves[name][0]) for name in names]
        if any(key not in transfers for key in keys):
            continue
        signature = tuple(transfers[key] for key in keys)
        anchor = anchors.setdefault(signature, wrapper)
        if anchor == wrapper:
            continue
        anchor_curves = models[anchor][2][4]
        channels = {}
        for name, (discrepancy, knots) in zip(names, signature):
            budget.tick(1 + len(knots))
            channels[name] = {
                "anchor_calibration": anchor_curves[name][0],
                "equivalent_calibration": curves[name][0],
                "canonical_knots": [[affine_worlds._wire_fraction(v, budget) for v in knot] for knot in knots],
                "canonical_output_discrepancy": affine_worlds._wire_fraction(discrepancy, budget),
            }
        equivalents.append({"anchor_wrapper": anchor, "equivalent_wrapper": wrapper, "channels": channels})
    return equivalents


def case_bounds(finding, budget):
    if finding["result_kind"] == "unresolved":
        return _Bounds([], None), {}
    target = finding["conditioned_target"]
    budget.tick(len(target["attainable_lower_bound"]) + len(target["attainable_upper_bound"]))
    bounds = _Bounds(closed_intervals.components(target["attainable_lower_bound"]),
                     closed_intervals.components(target["attainable_upper_bound"]))
    attained = {}
    for name, row in sorted(finding["attainment_by_world"].items()):
        pieces = row["attainable_lower_bound"]
        budget.tick(1 + len(pieces))
        attained[name] = closed_intervals.components(pieces)
    return bounds, attained
