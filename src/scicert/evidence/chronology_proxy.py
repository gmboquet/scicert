"""Conditional fossil count likelihoods on shared, continuous chronology support.

A climate history supplies a piecewise constant probability of occurrence per
sampling opportunity. All samples use one age-depth parameter and one shared
preservation/classification regime. The observed count is binomial conditional
on these quantities. Distinct declared families are conditionally independent.
Within-family event dependence is unspecified and bounded by Frechet limits.
There is no distribution on the chronology, the climate histories or the
preservation regimes. The result is a collection of likelihood bounds.
"""
from collections.abc import Mapping
from fractions import Fraction
from functools import lru_cache

from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.rational import format_q
from . import fossil_origin
from . import joint_chronology as chronology
from .fossil_observations import _binomial_registered_pmf


REQUEST = "scicert-chronology-proxy-request/1"
RESULT = "scicert-chronology-proxy-result/1"
RESPONSE = "scicert-climate-occurrence-histories/1"
PROCESS = "scicert-shared-fossil-process/1"
ACQUISITION = "scicert-proxy-count-acquisition/1"
LAW = "binomial-within-unit/frechet-within-family/conditionally-independent-families"
ROLES = ("fit","heldout","tuned")
MAX_CELLS = 32768
MAX_SCORE_BITS = 8192


def _fields(v, keys):
    require(type(v) is dict and set(v) == set(keys), "CHRONOLOGY_PROXY_FIELDS")


def _prob(value):
    p = chronology._number(value)
    require(0 <= p <= 1, "CHRONOLOGY_PROXY_PROBABILITY")
    return p


def _digest_ref(key):
    require(type(key) is str and len(key) == 71 and key.startswith("sha256:") and
            all(c in "0123456789abcdef" for c in key[7:]), "CHRONOLOGY_PROXY_DIGEST")
    return key


def _parse_model(raw):
    _fields(raw, ("format","axis","histories"))
    require(raw["format"] == RESPONSE and raw["axis"] == "calendar-year-BP1950","CHRONOLOGY_PROXY_RESPONSE")
    out = {}
    for d in chronology._rows(raw["histories"],12,2):
        _fields(d,("id","age_edges","occurrence_probability"))
        name = chronology._id(d["id"])
        edges = tuple(map(chronology._number,chronology._rows(d["age_edges"],32,2)))
        ps = tuple(map(_prob,chronology._rows(d["occurrence_probability"],31)))
        require(name not in out and len(edges) == len(ps)+1 and all(a<b for a,b in zip(edges,edges[1:])),
                "CHRONOLOGY_PROXY_CLIMATE_BINS")
        out[name] = (edges, ps)
    return out


def _parse_process(raw, samples, events):
    require(type(raw) is dict, "CHRONOLOGY_PROXY_PROCESS")
    mixed = raw.get("format") == fossil_origin.PROCESS
    fields = {"format", "law", "regimes"}
    _fields(raw, fields | {"origin_law"} if mixed else fields)
    require(raw["format"] in (PROCESS, fossil_origin.PROCESS) and raw["law"] == LAW, "CHRONOLOGY_PROXY_PROCESS")
    if mixed:
        require(raw["origin_law"] == fossil_origin.ORIGIN_LAW, "FOSSIL_ORIGIN_LAW")
    out = {}
    for d in chronology._rows(raw["regimes"],16):
        fields = {"id", "preservation", "detection", "sensitivity", "false_positive"}
        _fields(d, fields | {"source_weights_by_unit"} if mixed else fields)
        name = chronology._id(d["id"])
        require(name not in out, "CHRONOLOGY_PROXY_REGIME")
        sources = fossil_origin.parse_sources(d["source_weights_by_unit"], samples, events, _prob) if mixed else None
        out[name] = fossil_origin.Regime(*(_prob(d[k]) for k in ("preservation","detection","sensitivity","false_positive")),
                                        sources=sources)
    return out


def _observations(register, get_doc, events):
    samples, rows, ids = {}, {}, set()
    for spec in chronology._rows(register,64):
        _fields(spec, ("id","acquisition","event","unit","family","role"))
        row = get_doc(spec["acquisition"])
        _fields(row, ("format","id","unit","family","event","effort","status","count"))
        require(row["format"] == ACQUISITION and all(chronology._id(spec[k]) == row[k] for k in ("id","event","unit","family")),
                "CHRONOLOGY_PROXY_ACQUISITION")
        rid,unit = row["id"],row["unit"]
        require(rid not in ids and spec["role"] in ROLES and row["event"] in events, "CHRONOLOGY_PROXY_INVENTORY")
        ids.add(rid)
        n,observed,status = row["effort"],row["count"],row["status"]
        require(type(n) is int and 0 <= n <= 64, "CHRONOLOGY_PROXY_EFFORT")
        if status in ("missing","unsurveyed"):
            require(observed is None and ((n == 0) == (status == "unsurveyed")), "CHRONOLOGY_PROXY_MISSING")
        else:
            require(status in ("count","interval-censored") and n > 0 and type(observed) is list and len(observed)==2
                    and all(type(v) is int for v in observed) and 0 <= observed[0] <= observed[1] <= n
                    and ((observed[0] == observed[1]) == (status=="count")), "CHRONOLOGY_PROXY_COUNT")
        sample = {"family":row["family"],"event":row["event"],"effort":n,"status":status,"count":observed,"role":spec["role"]}
        if unit in samples:
            require(samples[unit] == sample, "CHRONOLOGY_PROXY_REPEATED_UNIT_CONFLICT")
        samples[unit] = sample
        rows[rid] = {"unit":unit,"source":spec["acquisition"], **sample}
    return samples,rows


def _dated_request(raw, selected_heldout, released_control):
    q = decode(raw,chronology.LIMITS)
    _fields(q,("format","request_id","model","calibration","controls","events","contrasts"))
    require(type(q["controls"]) is list and all(type(r) is dict and "source" in r for r in q["controls"]),
            "CHRONOLOGY_PROXY_CHRONOLOGY")
    if released_control is not None:
        # This derived request computes the validation cells. The original
        # chronology digest still binds the physical probes and their supports.
        name, pin = released_control
        require(selected_heldout is None, "CHRONOLOGY_PROXY_HELDOUT_SELECTION")
        q["controls"].append({"id": name, "source": pin, "role": "withheld"})
        selected_heldout = [name]
        raw = canonical(q, chronology.LIMITS)
    keys = [_digest_ref(q["model"]),_digest_ref(q["calibration"]),*[_digest_ref(r["source"]) for r in q["controls"]]]
    return q, raw, selected_heldout, keys


def _chronology(originals, raw, *, selected_heldout=None, released_control=None, include_cell_rows=False):
    """Recompute the dated-control polygons, then recover each event's affine age."""
    q, raw, selected_heldout, keys = _dated_request(raw, selected_heldout, released_control)
    files = {k:originals(k) for k in keys}
    report = chronology.evaluate_joint_chronology(raw,adopted_digest=raw_digest(raw),attachments=files,
                                                   selected_heldout=selected_heldout, include_cell_rows=include_cell_rows)
    _, sections = chronology._model(decode(files[q["model"]],chronology.LIMITS))
    events = {e["id"]:chronology._location(e) for e in q["events"]}
    return report, sections, events


def _bounded_chronology(originals, pin, *, selected_heldout=None, released_control=None):
    """Use the field study's authenticated bytes and the original chronology parser limits."""
    q, raw, selected, keys = _dated_request(originals.original(pin), selected_heldout, released_control)
    # A release creates a new dated request from the two adopted inputs. The
    # original request has already been authenticated under its own pin.
    adopted = pin if released_control is None else raw_digest(raw)

    return chronology._interpret_dates(q, adopted, originals.original, keys, selected, True)


def _age_strata(poly, ages, models, *, model_assignments=None):
    """Enumerate the exact singleton and open y strata of a response cell."""
    vertices = [tuple(map(Fraction, point)) for point in poly["vertices"]]
    lo = min(vertices, key=lambda point: point[1])
    hi = max(vertices, key=lambda point: point[1])
    cuts = {lo[1], hi[1]}
    for event, (a, b) in ages.items():
        applicable = models.values() if model_assignments is None else (models[name] for name in model_assignments[event])
        for edges, _ in applicable:
            endpoints = a + b * lo[1], a + b * hi[1]
            require(edges[0] <= min(endpoints) <= max(endpoints) <= edges[-1],
                    "CHRONOLOGY_PROXY_CLIMATE_EXTRAPOLATION")
            if b:
                for edge in edges[1:-1]:
                    y = (edge - a) / b
                    if lo[1] <= y <= hi[1]:
                        cuts.add(y)
    ordered = sorted(cuts)
    return lo, hi, sorted({(y, y) for y in ordered} | set(zip(ordered, ordered[1:])))


def _points(poly, ages, models, *, model_assignments=None):
    """Lift one witness per y stratum back to the same convex polygon."""
    lo, hi, strata = _age_strata(poly, ages, models, model_assignments=model_assignments)
    for lower, upper in strata:
        y = (lower + upper) / 2
        x = lo[0] if hi[1] == lo[1] else lo[0] + (hi[0] - lo[0]) * (y - lo[1]) / (hi[1] - lo[1])
        yield x, y


def _bounded(value):
    require(max(value.numerator.bit_length(),value.denominator.bit_length()) <= MAX_SCORE_BITS, "RESOURCE_LIMIT")
    return value


def _score(rows, pmfs):
    """Bound a simultaneous event for the requested observed units only."""
    families = {}
    for unit,sample in rows.items():
        if sample["count"] is not None:
            families.setdefault(sample["family"],[]).append(pmfs[unit])
    if not families:
        return None
    low,hi = Fraction(1),Fraction(1)
    for probabilities in families.values():
        low = _bounded(low*max(0,sum(probabilities)-len(probabilities)+1))
        hi = _bounded(hi*min(probabilities))
    return low,hi


def _collect(storage, key, scores, witness):
    if scores is None:
        return
    lo,hi = scores
    record = storage.setdefault(key, {"pieces":set(),"low":None,"high":None})
    record["pieces"].add((lo,hi))
    if record["low"] is None or lo < record["low"][0]:
        record["low"] = (lo,witness)
    if record["high"] is None or hi > record["high"][0]:
        record["high"] = (hi,witness)


def _output(v):
    return {"intervals":chronology._merge(v["pieces"]),
            "lower_witness":v["low"][1],"upper_witness":v["high"][1]}


def evaluate_chronology_proxy(request: bytes, *, adopted_digest: str, attachments: Mapping[str,bytes]) -> dict:
    """Compare two named climate histories against raw fossil counts on a common feasible chronology.

    Compare left minus right likelihood of all evaluated counts, with the same
    ages and preservation process in both models. The study may also include
    other registered alternative climates. No averaging over alternatives.
    """
    require(type(request) is bytes and raw_digest(request) == adopted_digest, "CHRONOLOGY_PROXY_REQUEST_PIN")
    q = decode(request,chronology.LIMITS)
    _fields(q,("format","request_id","chronology","chronology_support","responses","process","observations","comparison"))
    require(q["format"] == REQUEST and q["chronology_support"] in ("fit","fit-and-dated-heldout")
            and isinstance(attachments,Mapping), "CHRONOLOGY_PROXY_REQUEST")
    chronology._id(q["request_id"])
    used = set()
    def original(key):
        _digest_ref(key)
        raw = attachments.get(key)
        require(type(raw) is bytes and len(raw)<=chronology.LIMITS.bytes and raw_digest(raw)==key, "CHRONOLOGY_PROXY_ORIGINAL")
        used.add(key)
        return raw
    def doc(key):
        return decode(original(key),chronology.LIMITS)

    dated, sections, events = _chronology(original,original(q["chronology"]))
    models = _parse_model(doc(q["responses"]))
    comparisons = q["comparison"]
    require(type(comparisons) is list and len(comparisons)==2 and all(type(i) is str and i in models for i in comparisons)
            and comparisons[0]!=comparisons[1], "CHRONOLOGY_PROXY_COMPARISON")
    samples,original_rows = _observations(q["observations"],doc,events)
    process_record = doc(q["process"])
    processes = _parse_process(process_record, samples, events)
    require(used == set(attachments), "CHRONOLOGY_PROXY_ATTACHMENT_INVENTORY")
    target_units = {k:v for k,v in samples.items() if v["role"] != "tuned"}
    roles = {r:{k:v for k,v in samples.items() if v["role"] == r} for r in ("fit","heldout")}
    roles["joint"] = target_units
    trained_families = set(dated["declared_source_families_by_role"]["fit"]+dated["declared_source_families_by_role"]["tuned"])
    if q["chronology_support"] == "fit-and-dated-heldout":
        require(dated["declared_source_families_by_role"]["withheld"], "CHRONOLOGY_PROXY_DATED_HOLDOUT_REQUIRED")
        trained_families.update(dated["declared_source_families_by_role"]["withheld"])
    family_scope = fossil_origin.family_overlap(samples, processes, events, trained_families)
    @lru_cache(maxsize=4096)
    def count_probability(n,low,high,p):
        if low == 0 and high == n:
            return Fraction(1)
        require(n*max(p.denominator.bit_length(),1) <= MAX_SCORE_BITS, "RESOURCE_LIMIT")
        return _bounded(sum(_binomial_registered_pmf(n,p,0)[low:high+1]))

    totals = {r:{} for r in roles}
    differences = {}
    histories = {}
    considered = 0
    counted = {unit: v for unit, v in target_units.items() if v["count"] is not None}
    work_per_regime = {name: max(1, sum(len(regime.distribution(unit, sample)) for unit, sample in counted.items()))
                       for name, regime in processes.items()}
    for hid, dated_history in dated["histories"].items():
        cells = dated_history["fit_support" if q["chronology_support"]=="fit" else "fit_and_heldout_support"]
        scores = {r:{} for r in roles}
        diff = {}
        ages = fossil_origin.source_chronology(counted, processes, events, sections[hid], cells)
        deposits = {sample["event"]: chronology._age(events[sample["event"]],sections[hid]) for sample in counted.values()}
        for cell in cells or []:
            for point in _points(cell,ages,models):
                x,y = point
                event_ages = {e:chronology._at_y(age,y) for e,age in ages.items()}
                deposition_ages = {e: chronology._at_y(age,y) for e,age in deposits.items()}
                for proc, regime in processes.items():
                    considered += len(models)*work_per_regime[proc]
                    require(considered <= MAX_CELLS, "RESOURCE_LIMIT")
                    witness = {"chronology_history":hid,"calibration_cell":cell["calibration_cell"],
                               "parameters":chronology._wire((x,y)),"event_ages_bp_years":{e:format_q(a) for e,a in event_ages.items()},
                               "process_regime":proc}
                    if process_record["format"] == fossil_origin.PROCESS:
                        witness["deposit_ages_bp_years"] = {e: format_q(a) for e,a in deposition_ages.items()}
                    compared = {}
                    for model,(edges,occurrence) in models.items():
                        by_unit = {}
                        for unit,v in target_units.items():
                            if v["count"] is None:
                                continue
                            p = regime.detection_probability(unit, v, event_ages, (edges, occurrence))
                            by_unit[unit] = count_probability(v["effort"],*v["count"],p)
                        for role,rows in roles.items():
                            bounds = _score(rows,by_unit)
                            _collect(totals[role],model,bounds,witness)
                            _collect(scores[role],model,bounds,witness)
                            compared[model,role] = bounds
                    for role in roles:
                        left,right = (compared[m,role] for m in comparisons)
                        if left is not None:
                            delta = (_bounded(left[0]-right[1]),_bounded(left[1]-right[0]))
                            _collect(diff,role,delta,witness)
                            _collect(differences,role,delta,witness)
        histories[hid] = {"feasible_chronology":bool(cells),
                          "likelihood":{r:{k:_output(v) for k,v in table.items()} for r,table in scores.items()},
                          "paired_likelihood_difference":{r:_output(v) for r,v in diff.items()}}
    rejected = [k for k,v in totals["joint"].items() if v["high"][0] == 0]
    joint_difference = differences.get("joint")
    ordering = ("UNAVAILABLE" if joint_difference is None else "LEFT_STRICTLY_HIGHER" if joint_difference["low"][0] > 0
                else "RIGHT_STRICTLY_HIGHER" if joint_difference["high"][0] < 0 else "NO_UNIFORM_STRICT_ORDER")
    resolution = ("NO_FEASIBLE_CHRONOLOGY" if not any(r["feasible_chronology"] for r in histories.values()) else
                  "NO_OBSERVED_COUNTS" if joint_difference is None else "ALL_CLIMATE_HISTORIES_DISCONFIRMED" if len(rejected)==len(models)
                  else "CONDITIONAL_LIKELIHOOD_BOUNDS")
    return {"format":RESULT,"status":"OPEN","resolution":resolution,"request_id":q["request_id"],"request_sha256":adopted_digest,
            "chronology_sha256":q["chronology"],"chronology_resolution":dated["resolution"],"chronology_support":q["chronology_support"],
            "climate_response_sha256":q["responses"],"observation_process_sha256":q["process"],"source_digests":sorted(used),
            "observations":original_rows,"unique_sampling_units":len(samples),"histories":histories,
            "likelihood":{r:{k:_output(v) for k,v in table.items()} for r,table in totals.items()},
            "comparison":{"left":comparisons[0],"right":comparisons[1],"order":ordering,
                          "paired_likelihood_difference":{r:_output(v) for r,v in differences.items()}},
            "zero_joint_likelihood_histories":rejected,**family_scope,
            **({"fossil_origin_law": fossil_origin.ORIGIN_LAW} if process_record["format"] == fossil_origin.PROCESS else {}),
            "conditional_dependence_law":LAW,"conditional_on_pinned_observation_inventory":True,
            "global_holdout_custody_established":False,"posterior_probability_established":False,
            "empirical_confirmation_established":False,"extinction_established":False,"kernel_checked":False,
            "qualification_status":"NOT_QUALIFIED"}
