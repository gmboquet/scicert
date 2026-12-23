"""Lower held gauge archive requests to exact graph identities and native clock selections."""

from scicert.campaign.scientific_provenance import HELD, Source, is_pin
from scicert.core.errors import VerificationError

from .ast import LanguageError
from .modules import _expression_path
from .exact_wire import parse_rational
from .scientific_forecast_exposure import lower_exposure
from .scientific_forecast_producer import OPENING_MODES, PRODUCER_MODES, RESERVOIR_RUN
from .scientific_observation_comparison import native_sampling
from .scientific_prediction_projection import SOURCE_FORMAT
from .scientific_sensor import _contains
from .scientific_support import budget, elements, fields, label, need
from .studies.forecast_archive import HOUR, HOURS, ORIGIN, QUARTER, QUARTERS
from .studies.forecast_gauges import _selection, _SITE
from .types import unit_info

FORMAT = "scicert-scientific-native-gauge-score/1"
CAMELS = "camels-gb-v2-hourly/1"
UK_FLOW15 = "uk-flow15-points/1"
NATIVE_UNIT = "m^3/s"


def _source(row, span, *, kind):
    need(row.get("category") == "dataset" and "source_contract" in row and row["data_role"] in HELD
         and set(row["effective_roles"]) <= HELD, "ARCHIVE_ROLE",
         "use a typed held archive dataset", span)
    source = Source.from_wire(row["source_contract"])
    need(source.kind == kind, "ARCHIVE_ROLE", f"use a held dataset declared as {kind}", span)
    return source


def _native_observable(comparison, site, *, width, first, last, step, node):
    """Check exact physical sampling and the canonical end label of every selected mean."""
    observable = comparison["observable"]
    expected = native_sampling(width)
    for operand in ("predicted", "reference"):
        sampling = observable[f"{operand}_sampling"]
        if sampling is None:
            continue
        need(sampling == expected, "ARCHIVE_OBSERVABLE",
             "native hour means and quarter-hour point samples have distinct observation kernels", node)
        support = observable[f"{operand}_support"]
        clock = support["time"]
        need(support["space"]["id"] == site and (clock["clock"], clock["epoch"]) == ("utc", "unix")
             and _contains(clock, first, last, (True, True)), "ARCHIVE_OBSERVABLE",
             "the selected station and canonical UTC labels must fit exact declared observation support", node)
    metrology = observable.get("metrology")
    if metrology is not None:
        timing = metrology["timing"]
        if timing["period_s"] is not None:
            period = parse_rational(timing["period_s"])
            anchor = parse_rational(timing["clock"]["seconds"][0])
            need((first - anchor) % period == 0 and (first == last or step % period == 0),
                 "ARCHIVE_OBSERVABLE", "native samples are off the declared sensor label lattice", node)
    return observable["status"]


def lower_score_archive(node, rows, *, comparison, reference):
    need(comparison["phase"] == "held", "ARCHIVE_ROLE", "a gauge archive requires held validation", node)
    common = {"format", "site", "first_label_utc_s", "end_label_utc_s"}
    camels_fields = {"label_role", "clock_adoption", "flow_flags"}
    quarter_fields = {"metadata", "sites"}
    scoring = {"prediction_projection", "decision_score"}
    spec = fields(node, common, camels_fields | quarter_fields | scoring)
    format_name = label(spec["format"])
    need(format_name in {CAMELS, UK_FLOW15}, "ARCHIVE_FORMAT", "select a native held gauge archive", spec["format"])
    extras = camels_fields if format_name == CAMELS else quarter_fields
    need(spec.keys() - scoring == common | extras,
         "ARCHIVE_FIELD", "supply only the chosen gauge adapter's operands", node)
    site = label(spec["site"])
    first, end = (budget(spec[name]) for name in ("first_label_utc_s", "end_label_utc_s"))
    width, length, origin = ((HOUR, HOURS, ORIGIN) if format_name == CAMELS else
                             (QUARTER, QUARTERS, ORIGIN - 3 * QUARTER))
    try:
        _selection(site, first, end, origin=origin, width=width, length=length)
    except VerificationError as error:
        raise LanguageError("SCI_RSI_ARCHIVE_CLOCK", "use a bounded selection on the native UTC label grid", node.span) from error

    reference_row = rows[_expression_path(reference)[0]]
    source = _source(reference_row, reference, kind="observation")
    measured = reference_row["dataset"]["measurement"]
    if measured is not None:
        dimension, scale = unit_info(measured["unit"]["expression"])
        need((dimension, scale) == unit_info(NATIVE_UNIT), "ARCHIVE_UNIT",
             "a native gauge archive reference measures cubic metres per second", reference)
    selected = {"format": FORMAT, "status": "OPEN_CUSTODY", "adapter": format_name, "site": site,
                "labels_utc_s": [first, end], "reference": comparison["reference"], "step_s": width,
                "dependencies": [comparison["reference"]]}
    if format_name == CAMELS:
        role, clock = label(spec["label_role"]), label(spec["clock_adoption"])
        flags = [label(item) for item in elements(spec["flow_flags"])]
        need(role in {"interval_start", "interval_end"} and is_pin(clock), "ARCHIVE_CLOCK",
             "register the UTC label convention and its reviewed basis", node)
        need(bool(flags) and flags == sorted(set(flags))
             and all(len(flag) <= 32 and flag.isprintable() and flag.strip() == flag for flag in flags),
             "ARCHIVE_QUALITY", "declare distinct admitted flow flags in order", spec["flow_flags"])
        selected.update(label_role=role, clock_adoption=clock, flow_flags=flags)
        sample_start = first - width if role == "interval_end" else first
        physical = [sample_start, sample_start + end - first]
    else:
        meta = _expression_path(spec["metadata"])
        need(meta is not None and len(meta) == 1 and meta[0] in rows, "ARCHIVE_REFERENCE",
             "select the held UK-Flow15 metadata dataset", spec["metadata"])
        metadata_row = rows[meta[0]]
        metadata_source = _source(metadata_row, spec["metadata"], kind="configuration")
        metadata = metadata_row["identity"]
        need(metadata != selected["reference"] and metadata_source.original != source.original
             and metadata_source.consumer == source.consumer and metadata_source.role == source.role,
             "ARCHIVE_PAIR", "archive and metadata require distinct originals in the same held phase", spec["metadata"])
        sites = [label(item) for item in elements(spec["sites"])]
        need(site in sites and 0 < len(sites) <= 128 and len(set(sites)) == len(sites)
             and all(_SITE.fullmatch(item) for item in sites), "ARCHIVE_ROSTER",
             "declare the full station metadata roster and selected station", spec["sites"])
        selected.update(metadata=metadata, sites=sites, dependencies=sorted([comparison["reference"], metadata]))
        physical = [first, end - width]
    if source.event is not None:
        need(source.event.earliest <= physical[0] <= physical[1] <= source.event.latest,
             "ARCHIVE_SUPPORT", "the native samples must fit the declared original event support", node)
    mean_width = width if format_name == CAMELS else None
    first_comparison_label = physical[0] + (mean_width or 0)
    status = _native_observable(comparison, site, width=mean_width, first=first_comparison_label,
                                last=first_comparison_label + end - first - width, step=width, node=node)
    if "prediction_projection" in spec:
        term = spec["prediction_projection"]
        plan = fields(term, {"format", "baseline_original"}, {"authority"})
        baseline = label(plan["baseline_original"])
        need(label(plan["format"]) == SOURCE_FORMAT and is_pin(baseline) and status == "DECLARED_COMMON_OBSERVABLE",
             "ARCHIVE_PREDICTION_PROJECTION", "bind an original baseline and a common measured observable", term)
        selected["prediction_projection"] = {"format": SOURCE_FORMAT, "baseline_original": baseline}
        if "authority" in plan:
            from .scientific_compartment_panel_authority import AUTHORITY

            need(label(plan["authority"]) == AUTHORITY, "ARCHIVE_PROJECTION_AUTHORITY",
                 "select independent native authority for the retained compartment panels", plan["authority"])
            selected["prediction_projection"]["authority"] = AUTHORITY
    if "decision_score" in spec:
        term = spec["decision_score"]
        need("prediction_projection" in selected, "ARCHIVE_DECISION_SCORE",
             "bind the decision roster to exact retained forecast records", term)
        decision = lower_exposure(term, step=width, first_support=physical[0], unit=NATIVE_UNIT)
        binding = decision.get("producer_binding")
        if binding in PRODUCER_MODES:
            prediction = next(row for row in rows.values() if row.get("identity") == comparison["prediction"])
            forecast = prediction.get("archive", {})
            need("revision_policy" in forecast, "ARCHIVE_DECISION_PRODUCER",
                 "bind the issue evidence to the versioned native forecast archive", term)
            need(binding not in OPENING_MODES or "opening_state" in forecast, "ARCHIVE_DECISION_OPENING",
                 "enroll the original typed boundary opening in the issuing experiment", term)
            if binding == RESERVOIR_RUN:
                solver = forecast.get("conservative_run")
                need(solver is not None, "ARCHIVE_DECISION_RESERVOIR", "enroll the exact reservoir run", term)
                offset = solver["target_utc_s"][0] - physical[0]
                origin = decision["first_origin_utc_s"] + offset
                target = [physical[0] + offset, physical[0] + offset + (mean_width or 0)]
                by_origin = "producer_roster_sha256" in decision
                need(0 <= offset < end - first and offset % width == 0 and solver["target_utc_s"] == target
                     and (by_origin or end - first == width)
                     and forecast["cutoff_utc_s"] <= origin <= forecast["issue_utc_s"],
                     "ARCHIVE_DECISION_RESERVOIR",
                     "match the dated reservoir target to one slot and enroll a producer roster for multiple origins", term)
        selected["decision_score"] = decision
    return {**selected, "support_utc_s": physical, "observable_status": status}
