"""Exact tests of reported multichannel measurements under a finite joint error law.

For each atom, add the model-error vector to the original forecast, apply the
registered quadratic sensor response to the resulting support means, then add
that atom's measurement-error vector. A single unknown response discrepancy
parameter is shared by all channels and atoms. Conditional on its value, bin
probabilities follow by summing atom masses. Probability ordering gives an
exact conservative test for the resulting discrete experiment, including ties.
The v2 experiment pushes each atom's mass through a registered joint reporting
kernel at its analog signal before adding probability to the reported vector.
An attempted readout that fails is an outcome of that experiment.
"""
from bisect import bisect_right
from collections import defaultdict
from collections.abc import Mapping
from fractions import Fraction
from math import prod

from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.core.measures import unit
from scicert.core.types import unit_type
from scicert.numerics.rational import format_q
from . import reporting_kernel
from . import vector_observations as vec

REQUEST = "scicert-nonlinear-vector-comparison/1"
REPORTING_REQUEST = "scicert-nonlinear-vector-comparison/2"
OPERATOR = "scicert-quadratic-sensor-on-support-means/1"
LAW = "scicert-finite-joint-model-and-sensor-errors/1"
REPORTING_LAW = "scicert-finite-joint-model-and-sensor-errors/2"
OBSERVATIONS = "scicert-binned-multichannel-measurement/1"
REPORTING_OBSERVATIONS = "scicert-binned-multichannel-measurement/2"
UNREPORTED = "attempted-unreported"
METHOD = "probability-ordering-on-joint-detector-reports/v1"
ORIGINALS = ("observations", "predictions", "run", "operator", "joint_law")
CHANNEL = ("id", "quantity", "support", "unit")


def _rows(doc, low, high):
    require(type(doc) is list and low <= len(doc) <= high, "NONLINEAR_OBSERVATION_INVENTORY")
    return doc


def _wire(number):
    # Keep derived rationals representable by the verifier's result codec.
    require(max(number.numerator.bit_length(), number.denominator.bit_length()) <= 8192, "ARITHMETIC_LIMIT")
    return format_q(number)


def _channel(row, keys, original):
    vec._fields(row, (*CHANNEL, *keys), "NONLINEAR_OBSERVATION_CHANNEL")
    vec._label(row["id"])
    vec._label(row["quantity"])
    vec._support(row["support"])
    for key in ("frame", "time_datum"):
        original(row["support"][key])
    ty, scale, offset = unit(row["unit"])
    if ty[2] is not None:
        original(ty[2])
    return ty, scale, offset


def _operator(doc, case, original):
    vec._fields(doc, ("format", "case", "inputs", "outputs", "fit_inputs"), "NONLINEAR_OBSERVATION_OPERATOR")
    require(doc["format"] == OPERATOR and doc["case"] == case, "NONLINEAR_OBSERVATION_OPERATOR")
    inputs, outputs, indexes = [], [], {}
    for row in _rows(doc["inputs"], 1, 8):
        chart, scale, offset = _channel(row, ("anchor", "domain"), original)
        vec._span(row["domain"])
        domain = tuple(scale*vec._number(x) + offset for x in row["domain"])
        anchor = scale*vec._number(row["anchor"]) + offset
        require(row["id"] not in indexes, "NONLINEAR_OBSERVATION_DUPLICATE")
        indexes[row["id"]] = len(inputs)
        inputs.append((chart, scale, anchor, domain))
    ids = set()
    for row in _rows(doc["outputs"], 1, 8):
        chart, scale, offset = _channel(row, ("intercept", "terms", "shared_error_loading"), original)
        require(row["id"] not in ids, "NONLINEAR_OBSERVATION_DUPLICATE")
        ids.add(row["id"])
        terms = {}
        for term in _rows(row["terms"], 0, 44):
            vec._fields(term, ("inputs", "coefficient", "dimension"), "NONLINEAR_OBSERVATION_TERM")
            names = _rows(term["inputs"], 1, 2)
            require(all(type(n) is str and n in indexes for n in names), "NONLINEAR_OBSERVATION_INPUT")
            factors = tuple(sorted(indexes[n] for n in names))
            require(factors not in terms, "NONLINEAR_OBSERVATION_DUPLICATE_TERM")
            dimension = unit_type(term["dimension"])
            expected = tuple(d - sum(inputs[j][0][1][axis] for j in factors) for axis,d in enumerate(chart[1]))
            require(dimension == expected, "NONLINEAR_OBSERVATION_COEFFICIENT_DIMENSION")
            gain = vec._number(term["coefficient"])
            for j in factors:
                require(not gain or vec._same(row["support"], doc["inputs"][j]["support"]), "NONLINEAR_OBSERVATION_SUPPORT")
            terms[factors] = gain
        outputs.append((chart, scale, scale*vec._number(row["intercept"]) + offset,
                        scale*vec._number(row["shared_error_loading"]), terms))
    return inputs, outputs


def _reading_chart(row, channel):
    vec._fields(row, (*CHANNEL, "status", "value"), "NONLINEAR_OBSERVATION_RECORD")
    require(all(vec._same(row[k],channel[k]) for k in ("id","quantity","support")), "NONLINEAR_OBSERVATION_RECORD_BINDING")
    chart, scale, offset = unit(row["unit"])
    require(chart == unit(channel["unit"])[0], "NONLINEAR_OBSERVATION_RECORD_CHART")
    return scale, offset


def _detector(plan, row, channel, *, informative=False):
    vec._fields(plan, ("id", "mode", "edges"), "NONLINEAR_OBSERVATION_DETECTOR")
    require(plan["id"] == channel["id"], "NONLINEAR_OBSERVATION_DETECTOR")
    scale, offset = _reading_chart(row, channel)
    mode, status, reported = plan["mode"], row["status"], row["value"]
    if mode == "missing-by-design":
        require(plan["edges"] == [] and status == mode and reported is None, "NONLINEAR_OBSERVATION_MISSINGNESS")
        return (), None
    require(mode == "binned-detector", "NONLINEAR_OBSERVATION_DETECTOR")
    _, detector_scale, detector_offset = unit(channel["unit"])
    edges = tuple(detector_scale*vec._number(e) + detector_offset for e in _rows(plan["edges"],2,32))
    require(all(a < b for a,b in zip(edges,edges[1:])), "NONLINEAR_OBSERVATION_DETECTOR_EDGES")
    if informative and status == UNREPORTED:
        require(reported is None, "NONLINEAR_OBSERVATION_REPORTING_RULE")
        # All physical report bins are nonnegative. None is reserved for a
        # channel absent from the attempted acquisition by design.
        return edges, -1
    if status == "quantified":
        value = scale*vec._number(reported) + offset
        require(edges[0] <= value < edges[-1], "NONLINEAR_OBSERVATION_REPORTING_RULE")
        return edges, bisect_right(edges, value)
    require(status in ("below-detection", "above-saturation", "reported-interval")
            and type(reported) is list and len(reported) == 2, "NONLINEAR_OBSERVATION_REPORTING_RULE")
    endpoints = tuple(scale*vec._number(x)+offset if x is not None else None for x in reported)
    if status == "below-detection":
        require(endpoints == (None,edges[0]), "NONLINEAR_OBSERVATION_REPORTING_RULE")
        return edges, 0
    if status == "above-saturation":
        require(endpoints == (edges[-1],None), "NONLINEAR_OBSERVATION_REPORTING_RULE")
        return edges, len(edges)
    require(endpoints in list(zip(edges,edges[1:])), "NONLINEAR_OBSERVATION_REPORTING_RULE")
    return edges, edges.index(endpoints[0])+1


def _responses(law, operator, plan, inputs, outputs, prediction):
    informative = plan["format"] == REPORTING_REQUEST
    fields = ("format", "case", "operator", "predictions", "coordinates", "atoms", "estimation_inputs", "total_variation_allowance")
    vec._fields(law, (*fields,"reporting_kernel","total_variation_scope") if informative else fields, "NONLINEAR_OBSERVATION_LAW")
    require(law["format"] == (REPORTING_LAW if informative else LAW)
            and all(law[k] == plan[k] for k in ("case","operator","predictions"))
            and law["coordinates"] == "signed-increments-in-registered-channel-units", "NONLINEAR_OBSERVATION_LAW_BINDING")
    if informative:
        require(law["reporting_kernel"] == plan["reporting_kernel"] and law["total_variation_scope"] == reporting_kernel.TV_SCOPE,
                "NONLINEAR_OBSERVATION_REPORTING_BINDING")
    allowance = vec._number(law["total_variation_allowance"])
    require(0 <= allowance <= 1, "NONLINEAR_OBSERVATION_LAW_ALLOWANCE")
    predicted = []
    for row,channel in zip(_rows(prediction["rows"],len(inputs),len(inputs)), operator["inputs"], strict=True):
        scale, offset = _reading_chart(row, channel)
        require(row["status"] == "complete", "NONLINEAR_OBSERVATION_PREDICTION")
        predicted.append(scale * vec._number(row["value"]) + offset)
    atoms, joint_errors = [], []
    for atom in _rows(law["atoms"],1,256):
        vec._fields(atom, ("weight", "model_error", "measurement_error"), "NONLINEAR_OBSERVATION_ATOM")
        weight = vec._number(atom["weight"])
        require(weight > 0, "NONLINEAR_OBSERVATION_ATOM_WEIGHT")
        latent, errors = [], []
        for error, (_,scale,anchor,domain), p in zip(_rows(atom["model_error"],len(inputs),len(inputs)),
                                                     inputs, predicted, strict=True):
            errors.append(scale*vec._number(error))
            value = p + errors[-1]
            require(domain[0] <= value <= domain[1], "NONLINEAR_OBSERVATION_OUTSIDE_CALIBRATION_DOMAIN")
            latent.append(value-anchor)
        signal = []
        for (_,scale,intercept,_,terms), error in zip(outputs, _rows(atom["measurement_error"],len(outputs),len(outputs)), strict=True):
            errors.append(scale*vec._number(error))
            signal.append(intercept + errors[-1] +
                          sum(gain*prod(latent[j] for j in indices) for indices,gain in terms.items()))
        atoms.append((weight, tuple(signal)))
        joint_errors.append((weight, errors))
    require(sum(w for w,_ in atoms) == 1, "NONLINEAR_OBSERVATION_ATOM_NORMALIZATION")
    order = [(role, channel["id"]) for role, channels in (("model",operator["inputs"]),("measurement",operator["outputs"]))
             for channel in channels]
    means = [sum(w*errors[i] for w,errors in joint_errors) for i in range(len(order))]
    covariance = [[_wire(sum(w*(e[i]-means[i])*(e[j]-means[j]) for w,e in joint_errors)) for j in range(len(order))]
                  for i in range(len(order))]
    return atoms, allowance, {
        "order": [list(pair) for pair in order],
        "reference_dimensions": [list(c[0][1]) for c in inputs+outputs],
        "bias_in_reference_units": list(map(_wire,means)),
        "covariance_in_reference_unit_products": covariance,
    }


def _bins(values):
    return [UNREPORTED if index == -1 else index for index in values]


def _tails(atoms, outputs, detectors, active, reporting):
    observed = tuple(detectors[j][1] for j in active)
    # Every conditional joint report distribution is constant between consecutive
    # crossings of the detector edges and the mask kernel boundaries. At each
    # crossing use the detector's lower-inclusive bin; opposite signed loads
    # can make its joint report different from both adjacent open intervals.
    cuts = {Fraction(-1), Fraction(1)}
    thresholds = [(j,detectors[j][0]) for j in active]
    if reporting is not None:
        thresholds.extend(reporting.axes)
    for _,values in atoms:
        for j,edges in thresholds:
            slope = outputs[j][3]
            if slope:
                cuts.update(c for e in edges if -1 < (c := (e-values[j])/slope) < 1)
    ordered = sorted(cuts)
    probes = sorted(cuts | {(a+b)/2 for a,b in zip(ordered,ordered[1:])})
    require(len(atoms)*len(active)*len(probes) <= 2_000_000, "RESOURCE_LIMIT")
    low = high = None
    mask_work = 0
    for parameter in probes:
        histogram = defaultdict(Fraction)
        for weight, values in atoms:
            analog = {j:values[j]+parameter*outputs[j][3] for j in active}
            bins = tuple(bisect_right(detectors[j][0], analog[j]) for j in active)
            if reporting is None:
                histogram[bins] += weight
                continue
            outcomes = reporting.outcomes(analog)
            mask_work += len(outcomes)*len(active)
            require(mask_work <= 2_000_000, "RESOURCE_LIMIT")
            for mask, probability in outcomes:
                reported = tuple(b if emitted else -1 for b,emitted in zip(bins,mask,strict=True))
                histogram[reported] += weight*probability
        observed_mass = histogram.get(observed, Fraction())
        tail = sum((w for w in histogram.values() if w <= observed_mass), Fraction())
        if low is None or tail < low[0] or tail > high[0]:
            witness = {"shared_discrepancy_parameter":_wire(parameter), "observed_report_mass":_wire(observed_mass),
                       "tail_probability":_wire(tail),
                       "joint_reports":[{"bins":_bins(bins),"mass":_wire(mass)} for bins,mass in sorted(histogram.items())]}
            if low is None or tail < low[0]:
                low = tail, witness
            if high is None or tail > high[0]:
                high = tail, witness
    return low, high


def evaluate(request, *, adopted_digest, attachments):
    require(type(request) is bytes and raw_digest(request) == adopted_digest and isinstance(attachments,Mapping),
            "NONLINEAR_OBSERVATION_REQUEST")
    plan = decode(request, vec.LIMITS)
    fields = ("format","method","case","acquisition","run_id","model","configuration","reporting_plan","risk",*ORIGINALS)
    informative = type(plan) is dict and plan.get("format") == REPORTING_REQUEST
    vec._fields(plan, (*fields,"reporting_kernel") if informative else fields, "NONLINEAR_OBSERVATION_REQUEST")
    require(plan["format"] in (REQUEST, REPORTING_REQUEST) and plan["method"] == METHOD, "NONLINEAR_OBSERVATION_REQUEST")
    for key in ("case","acquisition","run_id"):
        vec._label(plan[key])
    require(plan["acquisition"] != plan["run_id"], "NONLINEAR_OBSERVATION_RUN")
    risk = vec._number(plan["risk"])
    require(0 < risk < 1, "NONLINEAR_OBSERVATION_RISK")
    seen = set()
    def original(key):
        vec._digest(key)
        raw = attachments.get(key)
        require(type(raw) is bytes and 0 < len(raw) <= 16_000_000 and raw_digest(raw) == key, "NONLINEAR_OBSERVATION_ORIGINAL")
        seen.add(key)
        return raw

    observation, prediction, run, operator, law = (decode(original(plan[k]), vec.LIMITS) for k in ORIGINALS)
    vec._fields(run, ("format","case","run_id","model","configuration","fit_inputs","prediction_digest"), "NONLINEAR_OBSERVATION_RUN")
    require(run["format"] == vec.RUN and all(run[k] == plan[k] for k in ("case","run_id","model","configuration"))
            and run["prediction_digest"] == plan["predictions"], "NONLINEAR_OBSERVATION_RUN")
    vec._fields(prediction, ("format","case","run_id","rows"), "NONLINEAR_OBSERVATION_PREDICTION")
    require(prediction["format"] == vec.PREDICTIONS and all(prediction[k] == plan[k] for k in ("case","run_id")),
            "NONLINEAR_OBSERVATION_PREDICTION")
    vec._fields(observation, ("format","case","acquisition","origin","partition","upstream","rows"), "NONLINEAR_OBSERVATION_RECORD")
    require(observation["format"] == (REPORTING_OBSERVATIONS if informative else OBSERVATIONS) and observation["partition"] == "validation"
            and all(observation[k] == plan[k] for k in ("case","acquisition"))
            and observation["origin"] in ("reported-measurement","synthetic"), "NONLINEAR_OBSERVATION_RECORD")
    inputs, outputs = _operator(operator, plan["case"], original)
    n = len(outputs)
    detectors = [_detector(p,row,c,informative=informative) for p,row,c in zip(_rows(plan["reporting_plan"],n,n),
                 _rows(observation["rows"],n,n), operator["outputs"], strict=True)]
    atoms, allowance, moments = _responses(law, operator, plan, inputs, outputs, prediction)
    sources = {plan["observations"], *vec._fit_inputs(observation["upstream"])}
    prior = {plan[k] for k in ("model","configuration","predictions","run","operator","joint_law")}
    prior.update(vec._fit_inputs(run["fit_inputs"]))
    prior.update(vec._fit_inputs(operator["fit_inputs"]))
    prior.update(vec._fit_inputs(law["estimation_inputs"]))
    active = [j for j,(_,reading) in enumerate(detectors) if reading is not None]
    reporting = None
    if informative:
        kernel = decode(original(plan["reporting_kernel"]), vec.LIMITS)
        reporting = reporting_kernel.parse(kernel, plan, operator["outputs"], active)
        prior.add(plan["reporting_kernel"])
        prior.update(reporting.estimation_inputs)
    require(sources.isdisjoint(prior), "NONLINEAR_OBSERVATION_DECLARED_LEAKAGE")
    for key in prior | sources:
        original(key)

    result = {
        "format":"scicert-nonlinear-observation-result/1", "method":METHOD, "request":adopted_digest,
        "case":plan["case"], "originals":sorted(seen), "acquisition":plan["acquisition"], "run_id":plan["run_id"],
        "origin":observation["origin"], "operator":plan["operator"], "joint_law":plan["joint_law"], "risk":plan["risk"],
        "tested_channels":[operator["outputs"][j]["id"] for j in active],
        "observed_bins":_bins(detectors[j][1] for j in active),
        "channels_missing_by_design":[operator["outputs"][j]["id"] for j in range(n) if j not in active],
        "nominal_mean_reference_by_channel":{c["id"]:_wire(sum(w*v[j] for w,v in atoms))
                                             for j,c in enumerate(operator["outputs"])},
        "joint_error_atoms":len(atoms), "joint_error_moments":moments,
        "total_variation_allowance":format_q(allowance), "arithmetic_error":"0/1",
        "total_variation_scope":"adopted bound on the joint detector-report law at the fixed true discrepancy parameter",
        "shared_discrepancy_domain":["-1/1","1/1"],
        "conditioning":"fixed forecast, operator on support means, specified joint error law and detector reporting plan",
        "finite_law_and_total_variation_allowance_empirically_established":False,
        "prospective_adoption_established":False, "external_model_execution_verified":False,
        "scientific_qualification_established":False,
    }
    if informative:
        result.update(format="scicert-nonlinear-observation-result/2", reporting_kernel=plan["reporting_kernel"],
                      channels_attempted_unreported=[operator["outputs"][j]["id"] for j in active if detectors[j][1] == -1],
                      reporting_condition="joint mask conditional on noisy analog signals before detector binning",
                      total_variation_scope=reporting_kernel.TV_SCOPE,
                      reporting_probabilities_empirically_established=False, complete_attempt_inventory_independently_verified=False)
    if not active:
        return {**result,"status":"NO_OBSERVED_CHANNELS","finite_law_tail_range":None,"robust_p_value":None,"witnesses":{}}
    low, high = _tails(atoms, outputs, detectors, active, reporting)
    # For every fixed admitted nuisance, probability ordering is super-uniform.
    # Taking the supremum preserves validity. An adopted TV allowance delta
    # can increase the probability of its rejection event by at most delta.
    p = min(Fraction(1), high[0]+allowance)
    status = ("INCOMPATIBLE_AT_DECLARED_RISK" if p <= risk else
              "UNRESOLVED_SHARED_DISCREPANCY" if low[0]+allowance <= risk else "NOT_REJECTED_AT_DECLARED_RISK")
    return {**result, "status":status, "finite_law_tail_range":[_wire(low[0]),_wire(high[0])],
            "robust_p_value":_wire(p), "witnesses":{"minimum":low[1],"maximum":high[1]}}


def evaluate_source(value, store, request):
    require(type(request) is bytes, "SCIENTIFIC_INDEPENDENT_REQUEST_REQUIRED")
    plan = decode(request, vec.LIMITS)
    require(type(plan) is dict and all(plan.get(k) == value[k+"_digest"] for k in ORIGINALS)
            and all(plan.get(k) == value[k] for k in ("case","risk")), "SCIENTIFIC_NONLINEAR_OBSERVATION_TARGET")
    return evaluate(request, adopted_digest=raw_digest(request), attachments=store)
