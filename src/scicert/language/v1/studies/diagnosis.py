"""Conditional attribution on exposed development support. No reference-store access."""
from fractions import Fraction as Q

from scicert.core.codec import raw_digest
from ..physical_source import _record, _text
from ..runtime import Quantity, RecordValue, _execute_checked
from ..types import unit_info
from .balance import bounded, require
from .equations import SCALAR
from .experiment import fields
from .inverse import LIMITS, exact, number
from .survey_design import _label, _laws

PROFILE = "discrepancy/v1"
CHANNELS = ("numerical", "boundary", "measurement", "parameter", "model_form", "missing_process")
BANDS = ("predicted", "margin", "reading")


def _coordinate(value, unit, node):
    dim, scale = unit_info(unit)
    if type(value) is Q:
        require(dim == SCALAR and scale == 1, "Dimensioned responses require physical quantities", node)
        return value
    require(type(value) is Quantity and value.dimension == dim, "Response dimension differs from observable", node)
    return bounded(value.reference_value / scale)


def _bands(checked, enabled, probe, block, units):
    """The observation and the top-level requirement are never law arguments."""
    arguments = {"vary_"+k: k in enabled for k in CHANNELS}
    result = _execute_checked(checked, {}, "effect", LIMITS, dict(arguments, probe=Q(probe)))
    value = result.value
    require(type(value) is RecordValue and value.name == "Effect" and value.fields.keys() == set(BANDS),
            "Return Effect(predicted, margin, reading)", block)
    bands = {}
    for k, pair in value.fields.items():
        require(type(pair) is RecordValue and pair.fields.keys() == {"low", "high"},
                "Use Band(low, high) at the matched support", block)
        low, high = (_coordinate(pair.fields[j], units[k], block) for j in ("low", "high"))
        require(type(low) is Q and type(high) is Q and low <= high, "Require ordered exact bounds", block)
        bands[k] = [bounded(low), bounded(high)]
    return bands, result.steps


def _change(after, before):
    return [bounded(after[0]-before[1]), bounded(after[1]-before[0])]


def _state(margin):
    return "POSITIVE" if margin[0] > 0 else "NONPOSITIVE" if margin[1] <= 0 else "UNRESOLVED"


def _one(checked, name, mask, reasons, probes, matched, baseline, block, units):
    readings, steps = {}, 0
    pair = None
    for i, (k, probe) in enumerate(probes.items(), 1):
        bands, charge = _bands(checked, mask, i, block, dict(units, reading=probe["unit"]))
        steps += charge
        current = bands["predicted"], bands["margin"]
        require(pair is None or current == pair,
                "Selecting a discriminator changed the matched forecast or decision", block)
        pair = current
        low, high = bands["reading"]
        pivot = probe["above"]
        readings[k] = dict(band=[low, high], above=True if low > pivot else False if high <= pivot else None,
                           contradicted_by="An independently qualified interval strictly below low or above high "
                                           "at this observable, site and time with the same readout operator.")
    predicted, margin = pair
    residual = None if matched is None else _change(predicted, matched)
    gap = None if residual is None else max(Q(0), residual[0], -residual[1])
    state = "OPEN" if gap is None else "SEPARATED" if gap else "NOT_EXCLUDED"
    return dict(name=name, line=block.span.line, channels=list(mask), basis=[reasons[c] for c in mask],
                predicted=predicted, margin=margin, decision=_state(margin), residual=residual, gap=gap,
                predicted_change=_change(predicted, baseline["predicted"]) if baseline else [Q(0), Q(0)],
                margin_change=_change(margin, baseline["margin"]) if baseline else [Q(0), Q(0)],
                diagnosis=state, probes=readings, steps=steps, contradicted_by="A calibrated independent comparison disjoint "
                "from predicted on the identical observation support, or a disjoint probe interval.")


def _probes(node):
    result = {}
    for k, entry in _record(node).items():
        spec = fields(entry, "observable unit support above experiment")
        result[k] = {name: _label(value) for name, value in spec.items() if name != "above"}
        result[k].update(above=number(spec["above"], SCALAR), line=entry.span.line)
    require(1 <= len(result) <= 8, "Specify one to eight measurements or experiments", node)
    require(len({(p["observable"], p["unit"], p["support"]) for p in result.values()}) == len(result),
            "Do not count the same observable twice", node)
    return result


def _cases(node, reasons):
    yield "unchanged", (), node
    for channel in CHANNELS:
        yield channel, (channel,), reasons[channel]
    combined = _record(node)
    require(1 <= len(combined) <= 16, "Supply one to sixteen justified joint changes", node)
    masks = set()
    for name, entry in combined.items():
        require(name not in {"unchanged", *CHANNELS}, "Use a distinct joint hypothesis name", entry)
        spec = fields(entry, "vary rationale")
        elements = spec["vary"]
        require(elements.kind == "array", "List the channels changed together", entry)
        selected = [_text(n) for n in elements["items"]]
        mask = tuple(k for k in CHANNELS if k in selected)
        require(2 <= len(mask) == len(selected) and mask not in masks,
                "Require a distinct set of at least two known channels without duplicates", entry)
        masks.add(mask)
        yield name, mask, entry


def evaluate(module, asset):
    blocks = [n for n in module.declarations if n.kind == "scientific"]
    require(len(blocks) == 1, "Use one exposed discrepancy study")
    block, = blocks
    spec = fields(block, "assurance use basis observation decision margin_unit channels joint probes")
    require(_text(spec["assurance"]) == PROFILE, "Expected discrepancy study", block)
    checked, bindings = _laws(module, spec["basis"], asset)
    observed = fields(spec["observation"], "role original observable unit support value uncertainty")
    require(_text(observed["role"]) == "exposed-development", "Only exposed development comparisons", block)
    matched = {k: _label(node) for k, node in observed.items() if k not in {"value", "uncertainty"}}
    y = number(observed["value"], SCALAR)
    radius = observed["uncertainty"]
    if radius.kind == "string":
        require(_text(radius) == "unknown", "Use an actual radius or unknown", radius)
        band = None
    else:
        r = number(radius, SCALAR)
        require(r >= 0, "Use a nonnegative instrument allowance", radius)
        band = [bounded(y-r), bounded(y+r)]
    matched.update(value=y, band=band)
    channels = fields(spec["channels"], " ".join(CHANNELS))
    reasons = {k: _label(v) for k, v in channels.items()}
    probes = _probes(spec["probes"])
    units = dict(predicted=matched["unit"], margin=_label(spec["margin_unit"]))
    cases = []
    for name, mask, node in _cases(spec["joint"], channels):
        row = _one(checked, name, mask, reasons, probes, band, cases[0] if cases else None, node, units)
        if len(mask) > 1:
            row["basis"].append(_label(_record(node)["rationale"]))
        cases.append(row)
    ordered = sorted(cases, key=lambda c: c["gap"] or Q(0))
    rank, last = 0, object()
    for c in ordered:
        if c["gap"] != last:
            rank, last = rank + 1, c["gap"]
        c["rank"] = rank if band is not None else None
    active = [c for c in ordered if c["diagnosis"] != "SEPARATED"]
    from .diagnosis_question import discriminate
    challenge = discriminate(raw_digest(module.source), probes, active)
    return exact(dict(profile=PROFILE, status="OPEN", use=_label(spec["use"]), bindings=bindings,
                      observation=matched, decision=_label(spec["decision"]), margin_unit=_label(spec["margin_unit"]),
                      strict_rule="margin > 0", cases=ordered, retained=[c["name"] for c in active],
                      probes=probes, challenge=challenge, work=sum(c["steps"] for c in cases),
                      conclusion=("MEASUREMENT_BOUND_MISSING" if band is None else
                                  "REOPEN_PREMISES" if not active else "UNDERDETERMINED"),
                      causal_identification=False, unseen_explanations_possible=True,
                      joint_feasibility_established=False, field_action_authorized=False))


def describe(result):
    obs = result["observation"]
    lines = [result["use"], f'{obs["observable"]}  {obs["support"]}  {obs["band"]} {obs["unit"]}',
             result["decision"] + "  positive margin in " + result["margin_unit"]]
    for c in result["cases"]:
        lines.append(f'  {c["name"]}  line {c["line"]}  rank {c["rank"]}  {c["diagnosis"]}  '
                     f'gap {c["gap"]}  change {c["predicted_change"]}  margin {c["margin"]}  {c["decision"]}')
    return lines + [result["conclusion"], result["challenge"]["next"],
                    "No unique cause, empirical qualification or authority to acquire data."]
