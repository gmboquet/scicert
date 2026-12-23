"""Publish chronology-mixture order on the original fitted posterior measure."""
from scicert.core.errors import require
from scicert.evidence import coupled_component_posterior, coupled_history
from scicert.numerics import closed_intervals

from . import calibrated_posterior_native as polygon
from . import coupled_chronology_native as hierarchy
from . import coupled_component_native as modes
from . import joint_identification_native as joint


LAW = hierarchy.POSTERIOR_LAW
ORDER_METHODS = (
    hierarchy.WINDOW + ".window_order_masses",
    hierarchy.WINDOW + ".checked_window_order",
    hierarchy.PRIOR + ".world_order_bands",
    LAW + ".reconstructed_order",
)
METHODS = (*ORDER_METHODS,
    modes.MEASURE + ".mode_order_bounds",
    modes.MODULE + ".reconstructed_mode_order",
)
ORDER_CLAIMS = (
    "registered_chronology_order_kernel_checked",
    "original_physical_order_probability_enclosures_kernel_checked",
    "chronology_mixture_order_uses_registered_component_weights_kernel_checked",
)
CLAIMS = (*ORDER_CLAIMS, "original_chronology_mode_conditional_order_kernel_checked")
DIRECTIONS = ("before", "after", "tie")


def _window_tables(src, windows):
    def render(bands):
        pairs = []
        for field in coupled_component_posterior.ORDER_FIELDS:
            part = polygon._band(bands[field], src.budget)
            complement = polygon._band(bands[field + "_complement"], src.budget)
            pairs.append(f"({part},{complement})")
        return "⟨" + ",".join(pairs) + "⟩"

    def by_world(world):
        reports = world["component_order_masses"]
        require(reports.keys() == windows.keys(), hierarchy.BINDING)
        by_window = {}
        for label, interval in sorted(windows.items()):
            src.budget.tick()
            key = closed_intervals.components([interval])[0]
            fields = reports[label]
            require(fields.keys() == set(coupled_component_posterior.ORDER_MASS_FIELDS)
                    and by_window.setdefault(key, (interval, fields))[1] == fields, hierarchy.BINDING)
        return joint._list(f"({polygon._band(interval,src.budget)},{render(fields)})"
                           for _, (interval, fields) in sorted(by_window.items()))

    table = polygon._quoted_map(src.finding["histories"], by_world)
    src.lines.append(f"def publishedModeWindowOrders : {LAW}.OrderTables := {table}")


def _original_lag(src, order):
    lag = order["second_minus_first_seconds"]
    require(set(lag["coefficients"]) == set(src.axes) and
            order["clock"] == "increasing-seconds-from-registered-datum", hierarchy.BINDING)
    columns = [lag["coefficients"][key] for key in src.axes]
    values = [lag["constant"], columns[0], columns[1] if len(columns) == 2 else "0/1"]
    form = ",".join(polygon._q(value, src.budget) for value in values)
    src.lines.extend([
        f"def publishedModeLag : SciCert.UQ.AffinePolygonMoments.Form := ⟨{form}⟩",
        "def registeredModeLag (r : Value) (docs : Materials) (name pin : String) := do",
        "  let q ← declaredPrior r docs",
        "  let w ← mixtureWorld r docs name pin",
        "  (SciCert.UQ.CoupledPosteriorOriginals.orderLag? w (some (q.first,q.second))).bind id",
    ])
    facts = []
    for i, (name, pin) in enumerate(src.laws.items()):
        ids = joint._string(name) + " " + joint._string(pin)
        label = f"originalModeLag{i}"
        statement = f"registeredModeLag r docs {ids} = some publishedModeLag"
        src.checked(label, statement.replace("r docs", "requestValue originalValues"))
        facts.append((label, statement))
    return facts


def _conditionals(src, check):
    finding, budget = src.finding, src.budget
    bounds = finding["chronology_mode_orders"]
    reports = finding["posteriors"]
    require(bounds.keys() == finding["chronology_prior"]["windows"].keys()
            and all(row["chronology_mode_orders"].keys() == bounds.keys() for row in reports.values()), hierarchy.BINDING)
    fields = tuple(coupled_component_posterior.ORDER_FIELDS.values())
    for label, row in bounds.items():
        require(row.keys() == set(fields) and all(
            p["chronology_mode_orders"][label].keys() == row.keys() for p in reports.values()), hierarchy.BINDING)

    def optional(value):
        return polygon._optional(value, lambda band: polygon._band(band, budget))

    def mode_reports(label):
        return joint._list(polygon._quoted_map(reports, lambda row: optional(row["chronology_mode_orders"][label][key]))
                           for key in fields)

    published_reports = joint._list(f"({joint._string(label)},{mode_reports(label)})" for label in sorted(bounds))
    published_hulls = polygon._quoted_map(bounds, lambda row: joint._list(optional(row[key]) for key in fields))
    src.lines.extend([
        "abbrev ModeOrderBounds := Option (ℚ × ℚ)",
        f"def publishedLabelledOrderReports : List (String × List (List (String × ModeOrderBounds))) := {published_reports}",
        f"def publishedLabelledOrderHulls : List (String × List ModeOrderBounds) := {published_hulls}",
        "def labelledOrderReports (r : Value) (docs : Materials) := (declaredPrior r docs).map fun q =>",
        "  q.windows.map fun (key,_) => (key,[SciCert.UQ.CalibratedPosteriorBounds.Direction.before,.after,.tie].map fun d =>",
        f"    {modes.MODULE}.modeOrderReport q worldMasses publishedModeWindowOrders key d)",
        "def labelledOrderHulls (r : Value) (docs : Materials) :=",
        f"  (labelledOrderReports r docs).map (List.map fun (key,rs) => (key,rs.map {modes.MODULE}.modeOrderHull))",
    ])
    check("sourceLabelledOrderReports", "labelledOrderReports r docs = some publishedLabelledOrderReports")
    check("sourceLabelledOrderHulls", "labelledOrderHulls r docs = some publishedLabelledOrderHulls")
    kind = joint._string(finding["chronology_mode_order_result_kind"])
    check("sourceLabelledOrderKind", "(declaredPrior r docs).map (fun q => "
          f"{modes.MODULE}.modeOrderKind q worldMasses publishedModeWindowOrders) = some {kind}")
    src.lines.extend([
        "def physicalLabelledModeOrder (r : Value) (docs : Materials) : Prop :=",
        f"  ∀ q, declaredPrior r docs = some q → {modes.MODULE}.ModeOrderSound q (mixtureWorld r docs) worldMasses publishedModeWindowOrders",
        "theorem originalLabelledModeOrder : physicalLabelledModeOrder requestValue originalValues := by",
        "  intro q hq",
        f"  have masses : {hierarchy.MODULE}.rowsOK q (mixtureWorld requestValue originalValues) worldMasses = true := by",
        "    simpa [mixtureChecks,hq] using sourceMasses",
        f"  have orders : {LAW}.orderChecks q (mixtureWorld requestValue originalValues) worldMasses publishedModeWindowOrders = true := by",
        "    simpa [modeOrderChecks,hq] using sourceModeOrderChecks",
        f"  exact {modes.MODULE}.reconstructed_mode_order q _ (by decide) worldMasses publishedModeWindowOrders",
        "    masses originalModeLowerMasses orders",
    ])
    src.audit("originalLabelledModeOrder")
    return "originalLabelledModeOrder", "physicalLabelledModeOrder r docs"


def emit(src, *, labelled=True):
    finding, budget = src.finding, src.budget
    order = finding["temporal_order"]
    prior = finding["chronology_prior"]
    require(all(order[field] == prior[field] for field in ("first", "second")), hierarchy.BINDING)
    _window_tables(src, prior["windows"])
    facts = _original_lag(src, order)

    def check(label, prop):
        src.checked(label, prop.replace("r docs", "requestValue originalValues"))
        facts.append((label, prop))

    src.lines.extend([
        "def modeOrderChecks (r : Value) (docs : Materials) : Option Bool := do",
        "  let q ← declaredPrior r docs",
        f"  return {LAW}.orderChecks q (mixtureWorld r docs) worldMasses publishedModeWindowOrders",
        "def modeOrderReports (r : Value) (docs : Materials) (d : SciCert.UQ.CalibratedPosteriorBounds.Direction) :=",
        f"  (declaredPrior r docs).map fun q => {LAW}.orderReports q worldMasses publishedModeWindowOrders d",
    ])
    check("sourceModeOrderChecks", "modeOrderChecks r docs = some true")
    hulls = finding["temporal_order_probabilities_over_priors"]
    candidates = []
    for i, (direction, (label, field)) in enumerate(zip(DIRECTIONS, coupled_history.ORDER_FIELDS, strict=True)):
        view = f"modeOrderReports r docs .{direction}"
        optional = lambda value: polygon._optional(value, lambda band: polygon._band(band, budget))
        by_prior = polygon._quoted_map(finding["posteriors"], lambda row: optional(row[field]))
        src.lines.append(f"def publishedModeOrder{i} : List (String × Option (ℚ × ℚ)) := {by_prior}")
        check(f"sourceModeOrderReports{i}",
              f"({view}).map (List.map fun (name,v) => (name,v.probability)) = some publishedModeOrder{i}")
        reported = optional(hulls[label] if hulls is not None else None)
        check(f"sourceModeOrderHull{i}", f"({view}).map {hierarchy.MODULE}.hull = some ({reported})")
        if hulls is not None and hulls[label] == ["1/1", "1/1"]:
            candidates.append(label)
    certain = next(iter(candidates), None)
    require(order["almost_sure_relation"] == certain and
            order["direction_established"] == (certain in ("first-before-second", "second-before-first")), hierarchy.BINDING)
    src.lines.extend([
        "def physicalModeOrder (r : Value) (docs : Materials) : Prop :=",
        f"  ∀ q, declaredPrior r docs = some q → {LAW}.OrderSound q (mixtureWorld r docs) worldMasses publishedModeWindowOrders",
        "theorem originalChronologyModeOrder : physicalModeOrder requestValue originalValues := by",
        "  intro q hq",
        f"  have masses : {hierarchy.MODULE}.rowsOK q (mixtureWorld requestValue originalValues) worldMasses = true := by",
        "    simpa [mixtureChecks,hq] using sourceMasses",
        f"  have canonical : {LAW}.canonicalChecks q (mixtureWorld requestValue originalValues) worldMasses = true := by",
        "    simpa [originalCalibrationCoverage,hq] using sourceCoverage",
        f"  have orders : {LAW}.orderChecks q (mixtureWorld requestValue originalValues) worldMasses publishedModeWindowOrders = true := by",
        "    simpa [modeOrderChecks,hq] using sourceModeOrderChecks",
        f"  exact {LAW}.reconstructed_order q _ (by decide) worldMasses publishedModeWindowOrders masses canonical orders",
    ])
    src.audit("originalChronologyModeOrder")
    facts.append(("originalChronologyModeOrder", "physicalModeOrder r docs"))
    if labelled:
        facts.append(_conditionals(src, check))
    return facts


def claims(finding, audits, *, labelled=True):
    labels = ["sourceModeOrderChecks", "originalChronologyModeOrder"]
    if labelled:
        labels.extend(("sourceLabelledOrderReports", "sourceLabelledOrderHulls",
                       "sourceLabelledOrderKind", "originalLabelledModeOrder"))
    labels.extend(f"originalModeLag{i}" for i in range(len(finding["histories"])))
    labels.extend(f"sourceModeOrder{kind}{i}" for kind in ("Reports", "Hull") for i in range(len(DIRECTIONS)))
    require(all(f"{hierarchy.flow.NAMESPACE}.{label}" in audits for label in labels), hierarchy.BINDING)
    return dict.fromkeys(CLAIMS if labelled else ORDER_CLAIMS, True)
