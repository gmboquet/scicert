"""Calibrated fossil/basin inference with coeval plate constraints and tracer transport.

A conjugate-marker acquisition constrains the relative plate trajectory on
the same age cell that sets burial time and stage-end access to the trap.
Conditional frame weights are supplied by the adopted transport law. Tracer
recovery and marker bands constrain; neither is a second fossil likelihood.
"""
from collections.abc import Mapping
from fractions import Fraction
from math import factorial

from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q
from . import calibrated_basin_charge as basin
from . import chronology_proxy as proxy
from . import fossil_history_posterior as posterior
from . import joint_chronology as dates
from . import paleogeography as paleo
from . import paleogeographic_charge as transport
from . import reservoir_charge as charge

REQUEST = "scicert-tectonic-basin-charge-request/1"
LAW = "scicert-plate-controlled-basin-migration/1"
METHOD = "local-feeder-survival-then-stage-end-coeval-conduit/v1"
REGISTER = "scicert-conjugate-plate-marker-register/1"
TIE = "scicert-coeval-conjugate-marker-acquisition/1"
PINS = ("basin_request","paleogeography","transport_law","tectonic_register")


def _trig(degrees):
    """Enclose sine and cosine of a registered angle in degrees by Taylor bounds."""
    quarter = degrees / 90
    if quarter.denominator == 1:
        sine, cosine = ((0,1),(1,0),(0,-1),(-1,0))[int(quarter) % 4]
        return (sine,sine), (cosine,cosine)
    # 3.141592653589793 < pi < 3.141592653589794. Round the argument to
    # a dyadic value first; sine and cosine are both 1-Lipschitz in radians.
    scale = 1 << 80
    pi_low = Fraction(3141592653589793,10**15)
    approx = degrees*pi_low/180
    x = Fraction(approx*scale // 1, scale)
    radius = abs(approx-x) + abs(degrees)/ (180*10**15) + abs(x)**33 / factorial(33)
    def interval(parity):
        center = sum((-1)**((i-parity)//2) * x**i / factorial(i) for i in range(parity,33,2))
        return max(-1,center-radius), min(1,center+radius)
    return interval(1), interval(0)


def _geodetic_offset(site, vector, radius):
    """WGS84 geodetic normal projected onto the reconstruction's reference sphere."""
    sin_lat, cos_lat = _trig(dates._number(site["latitude_deg"]))
    sin_lon, cos_lon = _trig(dates._number(site["longitude_deg"]))
    def product(a,b):
        corners = [x*y for x in a for y in b]
        return min(corners), max(corners)
    cartesian = [product(cos_lat,cos_lon), product(cos_lat,sin_lon), sin_lat]
    squared = sum(max(abs(lo-v),abs(hi-v))**2 for (lo,hi),v in zip(cartesian,vector,strict=True))
    return transport._root(radius*radius*squared,upper=True)


def _marker_rows(register, geo, frame, radius, checkpoints, raw, doc, occupied, blocked_families):
    paleo._fields(register, ("format","chronology","frames","measurement_method","measurements"))
    require(register["format"] == REGISTER and all(register[k] == geo[k] for k in ("frames","chronology")),
            "TECTONIC_MARKER_REGISTER")
    raw(register["measurement_method"])
    rows, roots, families = {}, set(), set()
    for row in dates._rows(register["measurements"],32):
        paleo._fields(row, ("source","event","family","left_plate","right_plate"))
        measurement = doc(row["source"])
        paleo._fields(measurement, ("format","sample","partition","frames","reference_datum","measurement_method","event","family",
                                    "left_plate","right_plate","left_unit_xyz","right_unit_xyz","position_chord_error_m",
                                    "chord_at_event_m","upstream"))
        require(measurement["format"] == TIE and measurement["partition"] == "fit" and
                all(measurement[k] == row[k] for k in ("event","family","left_plate","right_plate")) and
                all(measurement[k] == register[k] for k in ("measurement_method","frames")) and
                measurement["reference_datum"] == frame["reference_datum"] and dates._id(row["event"]) in checkpoints,
                "TECTONIC_MARKER_COORDINATES")
        name, family = dates._id(measurement["sample"]), dates._id(row["family"])
        pair = tuple(dates._id(row[s+"_plate"]) for s in ("left","right"))
        require(name not in rows and pair[0] != pair[1] and family not in blocked_families, "TECTONIC_MARKER_REUSE")
        vectors = [paleo._unit(measurement[s+"_unit_xyz"],3) for s in ("left","right")]
        band = charge._bounded(measurement["chord_at_event_m"],2*radius)
        error = dates._number(measurement["position_chord_error_m"])
        require(0 <= error <= 2*radius, "TECTONIC_MARKER_ERROR")
        parents = dates._rows(measurement["upstream"],32)
        for key in parents:
            raw(key)
        identities = {row["source"],*parents}
        require(len(identities) == 1+len(parents) and identities.isdisjoint(occupied | {register["measurement_method"]}),
                "TECTONIC_MEASUREMENT_REUSE")
        # Related repeat measurements intersect deterministic bands. They do
        # not supply independent probabilities or repeated factors.
        roots.update(identities)
        families.add(family)
        rows[name] = (pair, vectors, row["event"], error, band)
    return rows, roots, families


class _Routing:
    def __init__(self, branches, anchors, plates, site_plates, checkpoints, receiver_threshold, radius, efficiency, markers,
                 families, measurement_roots, fit_inputs, summary):
        self.branches, self.anchors, self.plates = branches, anchors, plates
        self.site_plates, self.checkpoints = site_plates, checkpoints
        self.reach, self.radius, self.efficiency = receiver_threshold, radius, efficiency
        self.markers = markers
        self.families, self.measurement_roots, self.fit_inputs = families, measurement_roots, fit_inputs
        self.summary = summary
        self.steps = 0
        self.access, self.marker_diagnostics = {}, {}

    @staticmethod
    def _record(table, key, low, high, state):
        if key not in table:
            table[key] = [low, high, {state}]
        else:
            row = table[key]
            row[0], row[1] = min(row[0],low), max(row[1],high)
            row[2].add(state)

    def expand(self, weights):
        result = {}
        for (archive,climate), row in weights.items():
            result[archive,climate] = {(mechanism,frame):proxy._bounded(weight * fraction)
                                       for mechanism,weight in row.items()
                                       for frame,fraction in self.branches[archive,mechanism].items() if weight and fraction}
        return result

    def cell(self, archive, frame, domain, ages, parameters):
        if self.efficiency is None:
            return False,False,parameters
        plates = self.plates[frame]
        possible = certain = True
        for sample, (pair, vectors, event, error, (low,high)) in self.markers.items():
            paths = [plates[p] for p in pair]
            self.steps += sum(len(path[0]) for path in paths)
            require(self.steps <= 1_000_000, "RESOURCE_LIMIT")
            d0,d1 = transport._distance_squared(paths,vectors,ages[event],*domain,self.radius)
            # The registered combined chord-error bound holds after rotation.
            allowed = d0 <= (high+error)**2 and d1 >= max(0,low-error)**2
            interior = (low == 0 or d0 >= (low+error)**2) and (high == 2*self.radius or
                                                                high >= error and d1 <= (high-error)**2)
            self._record(self.marker_diagnostics, (archive,frame,sample),
                         max(0,transport._root(d0,upper=False)-error), min(2*self.radius,transport._root(d1,upper=True)+error),
                         "COMPATIBLE" if interior else "UNCERTAIN" if allowed else "INCOMPATIBLE")
            possible &= allowed
            certain &= interior
        if not possible:
            return False,False,parameters
        paths = [plates[p] for p in self.site_plates]
        self.steps += len(self.checkpoints)*sum(len(path[0]) for path in paths)
        require(self.steps <= 1_000_000, "RESOURCE_LIMIT")
        source, initial, stages = parameters
        updated, geometry = transport._stages(domain,ages,self.anchors[archive],paths,self.checkpoints,stages,
                                              self.efficiency,self.radius,self.reach)
        for event, stage in updated.items():
            distance = tuple(map(Fraction,geometry[event]["distance_m"]))
            self._record(self.access,(archive,frame,event),*distance,geometry[event]["access"])
            # Original survival is the registered local feeder fraction. It
            # precedes the tracer-constrained regional conduit in this model.
            stage["migration_survival"] = charge._product(stages[event]["migration_survival"],stage["migration_survival"])
        # A later maturity measurement can constrain this same thermal
        # history. Its conversion is independent of any later migration.
        return True,certain,(source,initial,{**stages, **updated})

    def report(self):
        return {**self.summary,
                "marker_prediction_enclosures":[{"archive":a,"frame":f,"sample":s,"chord_m":dates._wire((lo,hi)),"states":sorted(v)}
                  for (a,f,s),(lo,hi,v) in sorted(self.marker_diagnostics.items())],
                "stage_access_enclosures":[{"archive":a,"frame":f,"stage_end":e,"chord_m":dates._wire((lo,hi)),"states":sorted(v)}
                  for (a,f,e),(lo,hi,v) in sorted(self.access.items())],
                "marker_prediction_scope":"outer chord bounds on all visited dated fossil-prior cells, before marker and maturity filtering",
                "access_scope":"enclosures visited on dated cells not excluded by the marker bounds, before maturity filtering"}


def _routing(outer, attachments, basin_request, basin_law, receiver, study, processes, sections, events, checkpoints, families, occupied, raw, doc):
    geo = doc(outer["paleogeography"])
    geo_result = paleo.evaluate(raw(outer["paleogeography"]),adopted_digest=outer["paleogeography"],attachments=attachments)
    for key in geo_result["originals"]:
        raw(key)
    geometry_roots = set(geo_result["originals"]) | {outer["paleogeography"]}
    require(geo["chronology"] == study["chronology"], "TECTONIC_COMMON_CHRONOLOGY")
    law = doc(outer["transport_law"])
    paleo._fields(law, ("format","method","basin_law","paleogeography","tectonic_register","receiver","source_acquisition",
                        "receiver_registration_error_m","maximum_chord_m","connected_survival","calibration_campaign",
                        "tracer_method","tracer_acquisitions","frames_given_archive_and_basin"))
    require(law["format"] == LAW and law["method"] == METHOD and law["basin_law"] == basin_request["basin_law"] and
            law["receiver"] == basin_request["receiver"] and all(law[k] == outer[k] for k in ("paleogeography","tectonic_register")),
            "TECTONIC_TRANSPORT_BINDING")
    frame_doc = doc(geo["frames"])
    radius, plates = paleo._frames(frame_doc,raw)
    sites = [doc(geo[k]) for k in ("left_site","right_site")]
    parsed = [paleo._site(s,frame_doc,events,radius) for s in sites]
    site_plates = [s["plate"] for s in sites]
    _,samples = proxy._observations(study["observations"],doc,events)
    anchor = samples.get(sites[0]["specimen"])
    require(anchor and anchor["source"] == law["source_acquisition"] and anchor["role"] == "fit" and
            anchor["event"] == parsed[0][0]["id"] and all(all(e == anchor["event"] or p == 0 for e,p in
                process.distribution(anchor["unit"],anchor)) for process in processes.values()), "TECTONIC_SOURCE_HORIZON")
    # The coordinate is geological host evidence regardless of whether the
    # classifier called a taxon correctly. It supplies no second likelihood.
    offset = _geodetic_offset(receiver,parsed[1][1],radius)
    registration_error = dates._number(law["receiver_registration_error_m"])
    require(sites[1]["specimen"] == receiver["site"] and 0 <= registration_error and offset+registration_error <= parsed[1][2],
            "TECTONIC_RECEIVER_REGISTRATION")
    reach = dates._number(law["maximum_chord_m"])
    require(0 <= reach <= 2*radius, "TECTONIC_TRANSPORT_REACH")
    anchors = {a:[(dates._age(loc,s),v,error) for loc,v,error in parsed] for a,s in sections.items()}
    roster = law["frames_given_archive_and_basin"]
    require(type(roster) is dict and roster.keys() == sections.keys(), "TECTONIC_BRANCH_PRIOR")
    branches = {}
    for archive, row in roster.items():
        require(type(row) is dict and row.keys() == basin_law["histories"].keys(), "TECTONIC_BRANCH_PRIOR")
        for name, weights in row.items():
            branches[archive,name] = posterior._weights(weights,geo["frames_by_history"][archive])
    roots = occupied | geometry_roots | {outer["tectonic_register"],outer["transport_law"]}
    register = doc(outer["tectonic_register"])
    markers, marker_roots, marker_families = _marker_rows(register,geo,frame_doc,radius,
                                                           checkpoints,raw,doc,roots,families)
    for pair,*_ in markers.values():
        require(all(set(pair) <= plate.keys() for plate in plates.values()), "TECTONIC_MARKER_PLATES")
    for k in ("calibration_campaign","tracer_method"):
        dates._id(law[k])
    tracer_roots = {proxy._digest_ref(key) for key in dates._rows(law["tracer_acquisitions"],32)}
    require(tracer_roots.isdisjoint(roots | marker_roots), "TECTONIC_MEASUREMENT_REUSE")
    prior = charge._bounded(law["connected_survival"],1)
    route_checkpoints = checkpoints[:checkpoints.index(basin_request["checkpoint"]) + 1]
    efficiency, tracers = transport._calibrate(law, {e:{"migration_survival":prior} for e in route_checkpoints[1:]},
                                               families | marker_families, doc)
    measurements = []
    for row in register["measurements"]:
        original = doc(row["source"])
        measurements.append({k:original[k] for k in ("sample","family","event","left_plate","right_plate","chord_at_event_m",
                                                       "position_chord_error_m")} | {"original":row["source"]})
    summary = {"frames":geo["frames"],"paleogeography":outer["paleogeography"],"transport_law":outer["transport_law"],
               "tectonic_register":outer["tectonic_register"],"marker_observations":measurements,"frame_weights":roster,
               "maximum_stage_end_chord_m":format_q(reach),"stage_ends_routed":route_checkpoints[1:],
               "tracer_calibration":tracers,"connected_survival":dates._wire(efficiency) if efficiency is not None else None,
               "tracer_status":"JOINTLY_COMPATIBLE" if efficiency is not None else "INCOMPATIBLE_WITH_COMMON_SURVIVAL",
               "tracer_premise":"a single bounded recovery fraction transfers from the connected tracer trials to all open regional stages",
               "receiver_geodetic_normal_offset_upper_m":format_q(offset),
               "datum_assumption":"1950-aligned spherical representation of the WGS84 geodetic normal with an adopted registration error",
               "marker_observation_law":"indicator that the coeval interplate chord is inside every measured band, subject to bounded marker location errors",
               "prior_premise":"the adopted discrete weights and plate paths precede conditioning on these marker measurements",
               "empirical_frame_prior_established":False,"tracer_transfer_established":False}
    measurement_roots = marker_roots | tracer_roots
    fit_inputs = geometry_roots | measurement_roots | {register["measurement_method"],outer["tectonic_register"],outer["transport_law"]}
    return _Routing(branches,anchors,plates,site_plates,route_checkpoints,reach,radius,efficiency,markers,
                    marker_families | {r["family"] for r in tracers.values()},measurement_roots,fit_inputs,summary)


def evaluate(request, *, adopted_digest, attachments):
    require(type(request) is bytes and raw_digest(request) == adopted_digest and isinstance(attachments,Mapping),
            "TECTONIC_BASIN_REQUEST")
    q = decode(request,dates.LIMITS)
    paleo._fields(q, ("format",*PINS,"formation","trap","checkpoint","basin_history","threshold_kg","risk"))
    require(q["format"] == REQUEST, "TECTONIC_BASIN_REQUEST")
    for k in PINS:
        proxy._digest_ref(q[k])
    original = attachments.get(q["basin_request"])
    require(type(original) is bytes and raw_digest(original) == q["basin_request"], "TECTONIC_BASIN_ORIGINAL")
    inner = decode(original,dates.LIMITS)
    require(type(inner) is dict and all(inner.get(k) == q[k] for k in ("formation","trap","checkpoint","basin_history","threshold_kg","risk")),
            "TECTONIC_BASIN_TARGET")
    def build(*args):
        return _routing(q, attachments, *args)
    result = basin._evaluate(original,adopted_digest=q["basin_request"],attachments=attachments,route_builder=build)
    return {**result,"format":"scicert-tectonic-basin-charge-result/1","request":adopted_digest,
            **{k:q[k] for k in PINS},"originals":sorted(set(result["originals"]) | {q["basin_request"]}),
            "conditioning":"joint dated fossil counts, calibrated response, fitted maturity and conjugate-marker reconstructions",
            "physical_scope":"registered local feeder followed by tracer-calibrated stage-end conduit access on one plate trajectory",
            "subsurface_flow_path_observed":False}


def evaluate_source(value, store, request):
    require(type(request) is bytes, "SCIENTIFIC_INDEPENDENT_REQUEST_REQUIRED")
    q = decode(request,dates.LIMITS)
    require(type(q) is dict and all(q.get(k) == value[k+"_digest"] for k in PINS) and
            all(q.get(k) == value[k] for k in ("formation","trap","checkpoint","basin_history","risk")) and
            q.get("threshold_kg") == value["threshold"] and value["target_unit"] == "kg", "SCIENTIFIC_TECTONIC_BASIN_TARGET")
    return evaluate(request,adopted_digest=raw_digest(request),attachments=store)
