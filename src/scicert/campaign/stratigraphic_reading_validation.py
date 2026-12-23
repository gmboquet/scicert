"""Score a frozen stratigraphic probability against the first signed proxy reading."""
from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, digest
from ..core.errors import require
from ..core.measures import measure_type, unit
from ..evidence import joint_chronology as dates
from ..numerics.closed_intervals import endpoint
from ..numerics.rational import rational
from ..packages.earth_science import stratigraphic_closed_reading_support as closed_support
from ..packages.earth_science import stratigraphic_evidence_comparison as comparison
from ..packages.earth_science import stratigraphic_posterior as posterior, stratigraphic_reading_update as update
from ..packages.earth_science import stratigraphic_joint_forecast as joint_forecast
from ..packages.earth_science import stratigraphic_prior_sensitivity as prior
from . import forecast_register as register, source_validation
from .proxy_validation import _referenced_pins
from .sealed_observations import json_identity

FORMAT = "scicert-prospective-stratigraphic-reading-issue/1"
UPDATE_FORMAT = "scicert-prospective-stratigraphic-reading-issue/2"
FORMATS = (FORMAT, UPDATE_FORMAT)
SUPPORT = "scicert-prospective-stratigraphic-reading-support/1"
BATCH_SUPPORT = "scicert-prospective-stratigraphic-reading-support/2"
READING = "scicert-prospective-stratigraphic-reading/1"
BATCH_READING = "scicert-prospective-stratigraphic-reading/2"
ADDITIONAL = "additional_readings"
RELEASE = "scicert-prospective-stratigraphic-reading-release/1"
RESULT = "scicert-prospective-stratigraphic-reading-result/1"
UPDATE_RESULT = "scicert-prospective-stratigraphic-reading-result/2"
UPDATE_FIELD = "posterior_update"
UPDATE_OPTIONS = {"retain_modes", "retain_prior_sensitivity", "after_selected_dates", "diagnose_batch_conflict",
                  "score_joint_forecast", closed_support.OPTION, closed_support.PROJECT, closed_support.COMPARE}
JOINT_SCORE = "joint_forecast_score"
FAMILY_SCORE = "prior_family_score"
CONDITIONED_DATES = "conditioned_on_dated_controls"
ERROR = "STRATIGRAPHIC_READING_RELEASE"
RULE = "binary-brier-loss/v1"


def read_support(raw, query):
    support = decode(raw, dates.LIMITS)
    base = {"format", "channel", "unit", "sample", "family", "collection"}
    require(type(support) is dict and support.get("format") in (SUPPORT, BATCH_SUPPORT), ERROR + "_SUPPORT")
    batch = support["format"] == BATCH_SUPPORT
    require(support.keys() == (base | {"additional"} if batch else base)
            and support["channel"] == query["channel"] and canonical(support["unit"]) == canonical(query["unit"]),
            ERROR + "_SUPPORT")
    if batch:
        extra = support["additional"]
        require(type(extra) is dict and 1 <= len(extra) < 64 and query["channel"] not in extra
                and all(type(row) is dict and row.keys() == {"unit", "sample", "family", "collection"}
                        for row in extra.values()), ERROR + "_SUPPORT")
    for row in (support, *support.get("additional", {}).values()):
        require(all(register._pin(row[k]) for k in ("family", "collection")), ERROR + "_SUPPORT")
        dates._id(row["sample"])
    return support


def acquisition_rows(support):
    return {support["channel"]: support, **dict(sorted(support.get("additional", {}).items()))}


def prepare(plan, request, fit, originals, raw):
    """Add the disjoint acquisition slot to the frozen fitted study inventory."""
    require(request["format"] == posterior.COUPLED_REQUEST and "future_reading" in fit, ERROR + "_REQUEST")
    if plan.get("retain_prior_sensitivity", False):
        require(prior.FIELD in fit, ERROR + "_PRIOR_FAMILY")
    if plan.get("after_selected_dates", False):
        selected = fit.get("heldout_validation", {})
        require(request["heldout_controls"] == selected.get("controls")
                and "future_reading_probabilities_by_prior" in selected, ERROR + "_DATE_PHASE")
    support_pin = plan["support"]
    support_raw = raw(support_pin)
    support = read_support(support_raw, fit["future_reading"])
    rows = acquisition_rows(support)
    require(support["format"] == SUPPORT or plan["format"] == UPDATE_FORMAT, ERROR + "_SUPPORT")
    require(not plan.get("diagnose_batch_conflict", False) or support["format"] == BATCH_SUPPORT, ERROR + "_SUPPORT")
    if plan.get("score_joint_forecast", False):
        phase = fit["heldout_validation"] if plan.get("after_selected_dates", False) else fit
        require(support["format"] == BATCH_SUPPORT and joint_forecast.NAMED in phase,
                ERROR + "_JOINT_FORECAST")
        _joint_intervals(fit, rows)

    budget = Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    for name, row in rows.items():
        for archive in fit["archives"].values():
            instrument = archive["instruments"].get(name)
            require(instrument is not None and instrument["role"] == "withheld"
                    and rational(instrument["triangular_half_width"], 8192) > 0
                    and unit(row["unit"], budget)[0] == measure_type(instrument["canonical_quantity_type"]),
                    ERROR + "_SUPPORT_INSTRUMENT")
    collections = {row["collection"]: raw(row["collection"]) for row in rows.values()}
    fitted = source_validation.identities(originals)
    for data in originals.values():
        fitted.update(_referenced_pins(data))
    collection_ids = {pin: json_identity(data) or pin for pin, data in collections.items()}
    descriptor_ids = source_validation.identities({support_pin: support_raw, **collections})
    families = {row["family"] for row in rows.values()}
    slots = {digest({"collection": collection_ids[row["collection"]], "sample": row["sample"]}) for row in rows.values()}
    require(support_pin not in collections and families.isdisjoint(descriptor_ids)
            and len(families) == len(slots) == len(rows), ERROR + "_SUPPORT")
    targets = descriptor_ids | families | slots
    require(targets.isdisjoint(fitted), ERROR + "_ROLE_REUSE")
    # Collections may refer to upstream artifacts under different byte encodings.
    collection_sources = {pin for data in collections.values() for pin in _referenced_pins(data)}
    require(collection_sources.isdisjoint(fitted), ERROR + "_ROLE_REUSE")
    return {"format": "scicert-frozen-stratigraphic-reading/1", "plan": digest(plan),
            "fit": digest(fit), "originals": sorted({*originals, support_pin, *collections}),
            "source_identities": sorted(fitted), "target_identities": sorted(targets | collection_sources)}


def read(support_pin, support_raw, reading_raw, query):
    support = read_support(support_raw, query)
    reading = decode(reading_raw, dates.LIMITS)
    batch = support["format"] == BATCH_SUPPORT
    fields = {"format", "support", "unit", "value"} | ({"additional"} if batch else set())
    require(type(reading) is dict and reading.keys() == fields
            and reading["format"] == (BATCH_READING if batch else READING) and reading["support"] == support_pin,
            ERROR + "_OBSERVATION")
    extra = reading.get("additional", {})
    require(type(extra) is dict and extra.keys() == support.get("additional", {}).keys()
            and all(type(row) is dict and row.keys() == {"unit", "value"} for row in extra.values()),
            ERROR + "_OBSERVATION")
    rows = {query["channel"]: reading, **extra}
    support_rows = acquisition_rows(support)
    require(all(canonical(row["unit"]) == canonical(support_rows[name]["unit"]) for name, row in rows.items()),
            ERROR + "_OBSERVATION")
    return support_rows, rows


def _coordinates(support, readings):
    budget = Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    values = []
    for name, row in support.items():
        _, scale, offset = unit(row["unit"], budget)
        value = rational(readings[name]["value"], 256)
        values.append((name, budget.fraction(budget.fraction(scale * value) + offset)))
    return tuple(values)


def coordinates(support_pin, support_raw, reading_raw, query):
    return _coordinates(*read(support_pin, support_raw, reading_raw, query))


def _joint_intervals(fit, roster):
    query = fit.get(joint_forecast.FIELD)
    require(type(query) is dict and query["channels"].keys() == roster.keys(), ERROR + "_JOINT_FORECAST")
    bands = None
    for archive in fit["archives"].values():
        registration = archive[joint_forecast.FIELD]
        require(registration.keys() == roster.keys(), ERROR + "_JOINT_FORECAST")
        intervals = {name: tuple(map(endpoint, row["canonical_interval"])) for name, row in registration.items()}
        if bands is None:
            bands = intervals
        require(bands == intervals, ERROR + "_JOINT_FORECAST")
    require(bands is not None, ERROR + "_JOINT_FORECAST")
    return bands


def _brier(hit, by_prior, kind):
    budget = Budget(Limits(arithmetic_bits=8192))
    losses, defined = {}, []
    for name, band in by_prior.items():
        losses[name] = None
        if band is not None:
            a, b = (rational(v, budget.limits.arithmetic_bits) for v in band)
            require(0 <= a <= b <= 1, ERROR + "_PROBABILITY")
            if hit:
                a, b = 1 - b, 1 - a
            bounds = tuple(budget.fraction(v * v) for v in (a, b))
            losses[name] = dates._wire(bounds)
            defined.append(bounds)
    complete = bool(losses) and len(defined) == len(losses)
    return {"score_rule": RULE, "result_kind": kind, "event_observed": hit, "brier_loss_by_prior": losses,
            "brier_loss_over_priors": (
                dates._wire((min(lo for lo, _ in defined), max(hi for _, hi in defined))) if complete else None)}


def score(support_pin, support_raw, released_pin, reading_raw, fit, *, after_selected_dates=False, score_joint=False):
    """Enclose loss under the preregistered date phase of the frozen forecast."""
    forecast = fit["heldout_validation"] if after_selected_dates else fit
    query = forecast["future_reading"]
    supports, readings = read(support_pin, support_raw, reading_raw, query)
    channel = query["channel"]
    support, reading = supports[channel], readings[channel]
    observed = rational(reading["value"], 256)
    additional = {name: {**row, "value": readings[name]["value"]} for name, row in supports.items() if name != channel}
    for row in additional.values():
        rational(row["value"], 256)
    lo, hi = (rational(query[k], 256) for k in ("lower", "upper"))
    scored = _brier(lo <= observed <= hi, forecast["future_reading_probabilities_by_prior"],
                    forecast["future_reading_result_kind"])
    output = {**scored, **({CONDITIONED_DATES: forecast["controls"]} if after_selected_dates else {}),
              **({ADDITIONAL: additional} if additional else {}),
              "release": released_pin, "support": support_pin, "channel": channel,
              "sample": support["sample"], "family": support["family"], "collection": support["collection"],
              "unit": support["unit"], "observed_reading": reading["value"]}
    if score_joint:
        bands = _joint_intervals(fit, supports)
        hits = {name: bands[name][0] <= value <= bands[name][1] for name, value in _coordinates(supports, readings)}
        hit = all(hits.values())
        joint_score = {
            "channel_events": hits,
            **_brier(hit, forecast[joint_forecast.NAMED], forecast[joint_forecast.KIND]),
        }
        if joint_forecast.FAMILY in forecast:
            by_vertex = {name: row[joint_forecast.VERTEX_PROBABILITY]
                         for name, row in forecast[joint_forecast.FAMILY]["vertices"].items()}
            joint_score[FAMILY_SCORE] = _brier(hit, by_vertex, forecast[joint_forecast.FAMILY_KIND])
        output[JOINT_SCORE] = joint_score
    return output


def validate_release(plan, receipt, frozen, pin, reading):
    from . import stratigraphic_validation as stratigraphy

    value = stratigraphy._source_binding(frozen[plan["source"]], plan["binding"], stratigraphy.POSTERIOR_OPERATOR)
    request, support = frozen[plan["request"]], plan["support"]
    conditioning = None
    if plan["format"] == UPDATE_FORMAT:
        conditioning = coordinates(support, frozen[support], reading, decode(request, dates.LIMITS)["future_reading"])
    after_dates = plan.get("after_selected_dates", False)
    fit = posterior.evaluate_source(value, frozen, request, released_reading=conditioning,
                                    reading_after_selected_dates=after_dates,
                                    retain_reading_modes=plan.get("retain_modes", False),
                                    retain_reading_prior_sensitivity=plan.get("retain_prior_sensitivity", False),
                                    diagnose_batch_conflict=plan.get("diagnose_batch_conflict", False),
                                    check_closed_support=plan.get(closed_support.OPTION, False),
                                    project_closed_target=plan.get(closed_support.PROJECT, False),
                                    compare_closed_target=plan.get(closed_support.COMPARE, False))
    followup = fit.pop(update.FIELD, None)
    if conditioning is not None and followup is None:
        followup = {"result_kind": "unresolved", "diagnostic": fit["diagnostic"]}
        fit = posterior.evaluate_source(value, frozen, request)
    require(digest(fit) == receipt["fit"], ERROR + "_FIT_CHANGED")
    result = score(support, frozen[support], pin, reading, fit, after_selected_dates=after_dates,
                   score_joint=plan.get("score_joint_forecast", False))
    if followup is not None:
        result[UPDATE_FIELD] = followup
    return result


def certify_release(plan, receipt, frozen, pin, reading, result, installation, proof_path, *, budget=None):
    from ..language.v1 import stratigraphic_posterior_native

    score_joint = plan.get("score_joint_forecast", False)
    require((JOINT_SCORE in result) == score_joint, ERROR + "_NATIVE_MISMATCH")
    support = plan["support"]
    proof = stratigraphic_posterior_native.certify(
        frozen[plan["source"]], frozen[plan["request"]], binding=plan["binding"], adopted_digest=plan["request"],
        attachments=frozen, installation=installation, proof_path=proof_path,
        reading_release=(support, frozen[support], pin, reading, result), budget=budget)
    fit = proof.pop("finding")
    followup = fit.pop(update.FIELD, None)
    if ADDITIONAL in result:
        require(proof.get("original_released_reading_roster_kernel_checked") is True, ERROR + "_NATIVE_MISMATCH")
    if "world_masses" in result.get(UPDATE_FIELD, {}):
        require(proof.get("original_released_reading_posterior_kernel_checked") is True
                and followup == result[UPDATE_FIELD], ERROR + "_NATIVE_MISMATCH")
        compare_target = plan.get(closed_support.COMPARE, False)
        project_target = plan.get(closed_support.PROJECT, False) or compare_target
        require((closed_support.FIELD in followup) == (plan.get(closed_support.OPTION, False) or project_target),
                ERROR + "_NATIVE_MISMATCH")
        if closed_support.FIELD in followup:
            support_report = followup[closed_support.FIELD]
            require(proof.get("original_released_reading_closed_support_kernel_checked") is True,
                    ERROR + "_NATIVE_MISMATCH")
            require((closed_support.TARGET in support_report) == project_target
                    and (not project_target or proof.get("original_released_reading_closed_target_kernel_checked") is True),
                    ERROR + "_NATIVE_MISMATCH")
            require((closed_support.NARROWING in support_report) == compare_target
                    and (not compare_target or proof.get("original_released_reading_target_narrowing_kernel_checked") is True),
                    ERROR + "_NATIVE_MISMATCH")
        if comparison.FIELD in followup:
            require(proof.get("original_history_evidence_pair_kernel_checked") is True
                    and proof.get("original_released_reading_history_evidence_comparison_kernel_checked") is True,
                    ERROR + "_NATIVE_MISMATCH")
        if plan.get("retain_modes", False):
            require(proof.get("original_released_reading_mode_probabilities_kernel_checked") is True,
                    ERROR + "_NATIVE_MISMATCH")
        if plan.get("retain_prior_sensitivity", False):
            require(proof.get("original_released_reading_prior_family_probabilities_kernel_checked") is True,
                    ERROR + "_NATIVE_MISMATCH")
            if prior.MODE_VERTICES in followup:
                require(proof.get("original_released_reading_prior_family_mode_probabilities_kernel_checked") is True,
                        ERROR + "_NATIVE_MISMATCH")
        if plan.get("diagnose_batch_conflict", False):
            require(proof.get("original_released_reading_batch_diagnosis_kernel_checked") is True,
                    ERROR + "_NATIVE_MISMATCH")
    after_dates = plan.get("after_selected_dates", False)
    forecast_claim = ("original_heldout_future_reading_probabilities_kernel_checked" if after_dates
                      else "original_fitted_future_reading_probabilities_kernel_checked")
    if score_joint:
        joint_claim = ("original_heldout_joint_future_reading_probabilities_kernel_checked" if after_dates
                       else "original_fitted_joint_future_reading_probabilities_kernel_checked")
        require(proof.get(joint_claim) is True and
                proof.get("original_released_joint_reading_forecast_loss_kernel_checked") is True,
                ERROR + "_NATIVE_MISMATCH")
        phase = fit["heldout_validation"] if after_dates else fit
        score_family = joint_forecast.FAMILY in phase
        require((FAMILY_SCORE in result[JOINT_SCORE]) == score_family, ERROR + "_NATIVE_MISMATCH")
        if score_family:
            family_claim = ("original_heldout_joint_future_reading_prior_family_kernel_checked" if after_dates
                            else "original_fitted_joint_future_reading_prior_family_kernel_checked")
            require(proof.get(family_claim) is True and
                    proof.get("original_released_joint_reading_prior_family_loss_kernel_checked") is True,
                    ERROR + "_NATIVE_MISMATCH")
    require((CONDITIONED_DATES in result) == after_dates and digest(fit) == receipt["fit"] and proof[forecast_claim]
            and proof["original_released_reading_forecast_loss_kernel_checked"]
            and proof["original_released_reading_date_phase_kernel_checked"]
            and proof["reading_release"] == {"support": support, "acquisition": pin, "score": digest(result)},
            ERROR + "_NATIVE_MISMATCH")
    return proof
