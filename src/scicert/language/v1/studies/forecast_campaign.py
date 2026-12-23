"""Binding for a source-owned, conditional ensemble and campaign.

Compute member summaries before any held input. Evaluate signed bands
only after the complete calendar is frozen. No operational filing or
independent release can be constructed by this adapter.
"""
from collections import Counter
from fractions import Fraction as Q

from scicert.core.codec import raw_digest
from ..ast import export
from ..runtime import EnumValue, Quantity, RecordValue
from . import encoded
from .balance import require, wire
from .experiment import fields
from .forecast_data import _need
from .forecast_regional import _invoke, _physical, _prefix
from .workflow import literal

CONTRACT = {
    "exposure": "public_historical_only", "threshold_policy": "surveyed_control_section",
    "scoring_support": "six_interval_means_and_separate_native_samples",
    "held_access": "fixed_roster_after_complete_issue",
    "prospective_access": "independent_one_use_release_only",
    "cohorts": ["historical", "future_whole_storms", "unseen_extremes"],
    "profiles": ["ungauged", "assisted"],
}
ROLES = ("design", "archived_summary", "archived_measurement", "original_filing", "reserved_rosters",
         "future_pair", "secondary_readouts")
HOUR = 3600
# Check nominal types as well as the distinct source spans. A different
# pure function cannot stand in for a reference or a transfer comparison.
INTERFACES = {
    "design": ("", "RegistrationView"),
    "archived_summary": ("target:ReplayWindow members:Array<EnsembleMember>", "Distribution"),
    "archived_arrival": ("target:ReplayWindow members:Array<MeanTrajectory>", "MeanArrivalDistribution"),
    "archived_measurement": ("target:ReplayWindow predicted:ForecastSummary observed:HydrographBands", "HeldOutcome"),
    "original_filing": ("target:AlertSupport issue:ForecastIssue held:HeldEvent", "ForecastOutcome"),
    "reserved_rosters": ("pair:PairedRosters", "RosterStatus"),
    "future_pair": ("pair:PairedRosters selection:CommittedSlot spec:TransferDesign trained:FitPartition "
                    "control_fit:FitPartition primary:ForecastIssue control:OperationalBenchmark "
                    "reference:HeldEvent measured:MagnitudeEvidence", "RegistrationResult"),
    "secondary_readouts": ("spec:TransferDesign cohort:FitPartition target:AlertSupport primary:ForecastIssue "
                           "held:HeldEvent control:OperationalBenchmark readout:ForecastOutcome "
                           "alternative:ForecastOutcome measured:HeldStormMagnitude original:OriginalAlertEvidence "
                           "original_benchmark:OriginalAlertEvidence spatial:SurveyEvidence", "TransferOutcome"),
}


def _type_name(node):
    if isinstance(node, (str, int, tuple)) or node.kind != "type":
        return "?"
    args = node["args"]
    return node["name"] + ("<"+",".join(map(_type_name,args))+">" if args else "")



def contract(node, model):
    roles = ROLES
    if node.kind == "record_value" and any(entry["name"] == "archived_arrival" for entry in node["members"]):
        roles += ("archived_arrival",)
    items = fields(node, " ".join((*roles, *CONTRACT, "initial_state", "historical_solver")))
    spec = {key: literal(value) for key,value in items.items()}
    require(all(spec[k] == value for k,value in CONTRACT.items()),
            "Separate historical and one-use cohorts, controls and evaluation roles", node)
    require(spec["initial_state"] in ("dated_stocks_and_complete_spinup", "physical_snapshot_only")
            and spec["historical_solver"] in ("source_euler_with_error_transport", "source_ssprk2"),
            "Select the initial inventory evidence and a supported integrator", node)
    functions = {n["name"]: n for n in model._checked.module.declarations if n.kind == "function"}
    first = min(n.span.start for n in model._checked.module.declarations if n.kind == "input")
    sites = {}
    for role in roles:
        name = spec[role]
        require(type(name) is str and name in functions and name not in sites,
                "Declare a distinct scientific operation for "+role, items[role])
        operation = functions[name]
        require(operation.span.end <= first and operation["effects"] == ("pure",),
                "Campaign operations must be closed before the forecast inputs", operation)
        signature = " ".join(p["name"]+":"+_type_name(p["type"]) for p in operation["parameters"])
        require(not operation["generics"] and (signature, _type_name(operation["result"])) == INTERFACES[role],
                "Wrong scientific interface for "+role, operation)
        sites[name] = export(operation.span)
    return {**spec, "operations": sites, "physical_source": model.source_sha256,
            "independent_release": "OPEN", "prospective_holdout_opened": False}


def _item(x):
    if type(x) is RecordValue:
        return {k: _item(v) for k,v in x.fields.items()}
    if type(x) is EnumValue:
        return {"case": x.case, "fields": [_item(v) for v in x.values]}
    if type(x) is Quantity:
        return {"si": wire(x.reference_value), "dimension": list(x.dimension)}
    if type(x) is Q:
        return wire(x)
    if isinstance(x, (list,tuple)):
        return [_item(v) for v in x]
    return x


def _window(issue, threshold):
    return RecordValue("ReplayWindow", dict(absolute_threshold=_physical(threshold, "m^3/s"),
                       window_start=_physical(issue, "s"), window_end=_physical(issue+6*HOUR, "s")))


def _member(path, issue):
    weights = Q(path["weight"])
    levels = tuple(map(Q, path["hourly_m3_s"]))
    _need(len(levels) == 6 and min(levels) >= 0 and weights > 0, "Missing conditional member support")
    peak = max(levels)
    # The earliest maximum of interval means. A mean peak time is the
    # expectation of the member times, never the argmax of mean flow.
    label = issue+(levels.index(peak)+1)*HOUR
    return RecordValue("EnsembleMember", dict(weight=_physical(weights,"1"), peak=_physical(peak,"m^3/s"),
                       peak_at=_physical(label,"s"), outlet_volume=_physical(HOUR*sum(levels),"m^3")))


def _band(name, unit, a, b):
    return RecordValue(name, dict(lower=_physical(a,unit),upper=_physical(b,unit)))


def _measured(site, issue, references, bounds):
    slots = [(site, issue+i*HOUR) for i in range(1,7)]
    values = [references.get(key,(None,))[0] for key in slots]
    if None in values:
        return None, "missing_hourly_mean"
    if any(key not in bounds for key in slots):
        return None, "missing_measurement_radius"
    intervals = [(max(Q(0), x-bounds[k][0]),x+bounds[k][0]) for x,k in zip(values,slots,strict=True)]
    lo,hi = zip(*intervals, strict=True)
    # For a given maximum at i earlier positions must be strictly
    # lower. Later positions may tie. These are outer possibilities
    # when simultaneous measurement errors are dependent.
    possible = [t for t,top in enumerate(hi)
                if all(top > x for x in lo[:t]) and all(top >= x for x in lo[t+1:])]
    _need(possible, "No earliest maximum in a complete six-hour observation box")
    first,last = (issue+(i+1)*HOUR for i in (min(possible),max(possible)))
    return RecordValue("HydrographBands", dict(
        peak=_band("DischargeBand","m^3/s", max(lo),max(hi)),
        peak_at=_band("TimeBand","s",first,last),
        outlet_volume=_band("VolumeBand","m^3",HOUR*sum(lo),HOUR*sum(hi)))), None


class Campaign:
    def __init__(self, model, node, sites, cycles, setting, warning, lead, expected):
        self.spec = contract(node, model)
        self.static = _prefix(model)
        design = _invoke(self.static, self.spec["design"])
        _need(type(design) is RecordValue and design.name == "RegistrationView", "Missing campaign design")
        calendar = design.fields["calendar"].fields
        target = design.fields["target"].fields
        clock = warning["clock"]
        times = {"first_cycle_utc": cycles[0], "cadence": clock["cycle_hours"]*HOUR,
                 "processing_reserve": clock["publication_reserve_s"], "warning_horizon": 6*HOUR,
                 "minimum_sampled_lead": lead, "acquisition_step": 900,
                 "causal_history": warning["separation_hours"]*HOUR}
        _need(tuple(calendar["sites"]) == tuple(sites) and calendar["cycles"] == len(cycles)
              and all(calendar[k] == _physical(value,"s") for k,value in times.items())
              and tuple(calendar["phases"]) == tuple(_physical(i*HOUR,"s") for i in clock["decision_hours"]),
              "The registered issuance grid differs from the forecast or gauge source")
        _need(target["target_events"] == target["required_useful"] == expected
              and target["scheduled_gauge_cycles"] == len(sites)*len(cycles)
              and target["scheduled_deadlines"] == 2*len(sites)*len(cycles)
              and all(target[k] == 0 for k in ("allowed_outside","allowed_duplicate","allowed_short",
                                             "allowed_missed","allowed_late_inputs")),
              "The full registered exposure and no-harm target are required")
        for name, kind in (("future_independent","FutureWholeStormsAndGauges"),
                           ("extreme_transfer","UnseenExtremeRegime")):
            record = design.fields[name].fields
            _need(record["population"].case == kind
                  and {x.case for x in record["profiles"]} == {"StrictUngauged","DeclaredGaugeAssisted"}
                  and {"FirstReferenceReleaseAndIndependentCustody", "IndependentStoppingAndPowerAdoption",
                       "FrozenCandidateAndWholeExposure"} <= {x.case for x in record["blockers"]},
                  "Separate the two prospective populations with independent evidence")
        self.spec.update(registration=_item(design), selected_profile=setting, status="historical_conditional_only")
        self.sites = frozenset(sites)
        self.deadlines = frozenset(cycle+h*HOUR for cycle in cycles for h in clock["decision_hours"])
        self.expected = len(sites)*len(cycles)*2
        _need(len(self.deadlines)*len(self.sites) == self.expected, "Duplicate registered deadline")
        self.filed = {}

    def forecast(self, row, details):
        key = row["site"], row["issue"]
        _need(key[0] in self.sites and key[1] in self.deadlines, "Unregistered historical forecast")
        _need(key not in self.filed, "Duplicate historical forecast")
        arrival = self.spec.get("archived_arrival")
        if not row["hourly"]:
            self.filed[key] = None
            result = {"status": "no_trajectory"}
            if arrival is not None:
                result["mean_arrival"] = {"status": "OPEN_NO_MODEL_TRAJECTORY"}
            return result
        members = tuple(_member(p,row["issue"]) for p in details["paths"])
        window = _window(row["issue"],row["threshold"])
        result = _invoke(self.static,self.spec["archived_summary"],target=window,members=members)
        _need(type(result) is EnumValue and result.enum_name == "Distribution" and result.case == "Assessed",
              "Invalid ensemble for the registered six-hour window")
        summary, = result.values
        _need(summary.fields["probability_at_or_above"] == _physical(row["exceedance_probability"],"1"),
              "The member event definition differs from the forecast")
        prediction = {"status": "exposed_prediction", "summary": _item(summary)}
        if arrival is not None:
            from .forecast_arrival import evaluate as evaluate_arrival

            prediction["mean_arrival"] = evaluate_arrival(
                self.static, arrival, window, details["paths"], expected_weight=(row["lower"], row["upper"]))
        self.filed[key] = summary
        return prediction

    def compare(self, slots, references, bounds):
        _need(len(slots) == self.expected and slots.keys() == self.filed.keys(),
              "Campaign scorer needs the complete fixed issuance roster")
        counts, rows = Counter(), []
        for key,(index,row) in slots.items():
            summary = self.filed[key]
            band, reason = _measured(*key,references,bounds)
            if summary is None:
                reason = "no_forecast"
            result = None
            if not reason:
                result = _invoke(self.static,self.spec["archived_measurement"],
                                 target=_window(row["issue"],row["threshold"]),predicted=summary,observed=band)
                _need(type(result) is EnumValue and result.enum_name == "HeldOutcome",
                      "Independent comparison must produce a held outcome")
                reason = result.case
            rows.append([index, reason, _item(result)])
            counts[reason] += 1
        return {"columns":["journal_index","status","assessment"], "rows":rows,
                "row_sha256":raw_digest(encoded(rows)), "counts":dict(counts),
                "scope":"Conditional on complete hourly means and simultaneous radii. Original issuance, "
                        "receipt, instrument applicability and independent release remain open.",
                "original_issue":False,"consumes_future_reference":False}
