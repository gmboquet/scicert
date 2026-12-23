"""Fit guarded-response readings made at the target probe's shared physical age."""
from bisect import bisect_left, bisect_right
from heapq import merge

from ..core.codec import canonical
from ..core.errors import require
from ..numerics import affine_projection, closed_intervals, coupled_history as flow
from ..numerics.calibrated_history_projection import project_branches, subset_witness
from ..numerics.continuous_forward import Response
from . import affine_worlds, coupled_guarded_observations as observations, coupled_guarded_response as guarded
from . import coupled_history_attainment, forward_worlds
from . import finite_world_measurements as model
from .coupled_guarded_observations import guarded_request


REQUEST = "scicert-coupled-guarded-epoch-request/1"
RESULT = "scicert-coupled-guarded-epoch-result/1"
OBSERVATIONS = "scicert-guarded-epoch-observation-set/1"
DATED_REQUEST = "scicert-coupled-guarded-epoch-request/2"
DATED_RESULT = "scicert-coupled-guarded-epoch-result/2"
DATED_OBSERVATIONS = "scicert-guarded-epoch-observation-set/2"
READOUT_REQUEST = "scicert-coupled-guarded-epoch-request/3"
READOUT_RESULT = "scicert-coupled-guarded-epoch-result/3"
DATED_RESULTS = (DATED_RESULT, READOUT_RESULT)
RESULTS = (RESULT, *DATED_RESULTS)
EPOCH = "original-target-probe-age"
EXACT_PROJECTIONS = ("acquisition_age", "acquisition_state", "terminal")
INDIVIDUAL_CONFLICT = "individually-attainable-jointly-incompatible"


def _merged_bands(ordered, budget):
    current = None
    for lo, hi in ordered:
        budget.tick()
        if current is not None and lo <= current[1]:
            current = current[0], max(current[1], hi)
        else:
            if current is not None:
                yield current
            current = lo, hi
    if current is not None:
        yield current


def _merge_interval_streams(streams, size, budget):
    """Merge ordered interval streams, retaining and charging only disjoint components."""
    regions, wires = [], []
    used = 2
    for band in _merged_bands(merge(*streams), budget):
        wire = guarded._wire(band, budget)
        used += len(wire[0]) + len(wire[1]) + 8
        require(size + used <= budget.limits.bytes and len(regions) < budget.limits.nodes,
                "RESOURCE_LIMIT", "Combined conditioned interval regions")
        regions.append(band)
        wires.append(wire)
    return regions, wires, used


def _projection_fields(prefix, wires):
    require(wires, "GUARDED_EPOCH_AGE_FIT")
    return {prefix + "_regions": wires, prefix + "_bounds": [wires[0][0], wires[-1][1]]}


def singleton_worlds(worlds, prefix):
    """Identify one physically inhabited world for each enclosed singleton."""
    witnesses = {}
    for name, row in sorted(worlds.items()):
        regions = row[prefix + "_regions"]
        if row["fit_status"] == "inhabited" and len(regions) == 1 and regions[0][0] == regions[0][1]:
            witnesses.setdefault(regions[0][0], name)
    return witnesses


def _exact_projection(result, prefix, budget):
    if result["fit_status"] == "excluded":
        return []
    if result["fit_status"] != "inhabited":
        return None
    outer = result[prefix + "_regions"]
    budget.tick(len(result["worlds"]) + len(outer))
    witnesses = singleton_worlds(result["worlds"], prefix)
    if all(lo == hi and lo in witnesses for lo, hi in outer):
        return outer
    return None


class _OriginalTargetEpoch:
    name = EPOCH
    request_format = REQUEST
    result_format = RESULT
    ensemble_format = OBSERVATIONS

    def __init__(self):
        self.roots = {}
        self.fit_inputs = {}
        self.point_meshes = {}
        self.acquisition_windows = {}
        self.date_witnesses = {}
        self.date_exclusions = {}
        self.date_refinements = {}
        self.date_certificates = {}
        self.date_certificate_bytes = 0
        self.date_projections = {}
        self.dates_constrain = False

    def select_format(self, request_format, result):
        if request_format in (DATED_REQUEST, READOUT_REQUEST):
            self.request_format = request_format
            self.result_format = READOUT_RESULT if request_format == READOUT_REQUEST else DATED_RESULT
            self.ensemble_format = DATED_OBSERVATIONS
            self.dates_constrain = True
            result.update(format=self.result_format, admissible_epoch_age_bounds=None)

    def unavailable_projections(self):
        if self.result_format == READOUT_RESULT:
            return dict.fromkeys(("earliest_possible_hit_by_law", "acquisition_age_window_by_law",
                                  "acquisition_state_regions_by_law", "acquisition_state_regions", "acquisition_state_bounds",
                                  "individual_epoch_witnesses", *(f"exact_{prefix}_regions" for prefix in EXACT_PROJECTIONS))) | {
                                      "reading_conflict_status": "unresolved",
                                  }
        return {}

    @property
    def requires_triggered_response(self):
        return self.result_format == READOUT_RESULT

    def _set_acquisition_bounds(self, ages, result, budget):
        self.acquisition_bounds = ages
        self.shift = None if ages is None else self._date_shift(ages, budget)
        result["terminal_shift_bounds"] = guarded._wire(self.shift, budget)

    def intersect_dates(self, readings, result, budget):
        if self.dates_constrain:
            lower, upper = self.age_bounds
            for reading in readings.values():
                budget.tick()
                lower, upper = max(lower, reading.date[0]), min(upper, reading.date[1])
            self._set_acquisition_bounds((lower, upper) if lower <= upper else None, result, budget)
            result["admissible_epoch_age_bounds"] = guarded._wire(self.acquisition_bounds, budget)

    def _guard_window(self, pin, dates):
        early, _ = self.roots[pin]
        if early is not None and dates is not None and early <= dates[1]:
            return max(dates[0], early), dates[1]
        return None

    def register(self, ref, bounds, start, end, rate, result, budget, materials):
        probe = ref["probes"]["target"]
        require(probe["time_datum"] == result["time_datum"], "GUARDED_EPOCH_CLOCK")
        age = flow._form(probe["age"], bounds, budget)
        self.age_form = age.get(0, flow.ZERO), tuple(age.get(i, flow.ZERO) for i in range(1, len(bounds) + 1))
        box = flow._range(age, tuple(bounds.values()), budget)
        model._inventory(ref["nuisance_constraints"], 0)
        constrained = bool(ref["nuisance_constraints"]) and any(i != 0 for i in age)
        result.update(epoch_age=probe["age"], epoch_age_box=guarded._wire(box, budget),
                      epoch_age_basis="constrained-prior" if constrained else "coordinate-box")
        projection = None
        if constrained:
            # Use the original row order, without adding any fitted measurement bands.
            axes = tuple(bounds)
            rows = affine_worlds._prior(ref, bounds, axes)
            projection = affine_projection.project(tuple(rows.values()), len(axes), *self.age_form, budget=budget)
            a, b = projection["lower"][0], projection["upper"][0]
        else:
            a, b = box
        if materials is not None:
            materials["epoch_age_projection"] = projection
        require(start <= a <= b <= end, "GUARDED_EPOCH_WINDOW", "The original target probe age must lie inside the monitoring window")
        result["epoch_age_bounds"] = guarded._wire((a, b), budget)
        self.age_bounds = a, b
        self.end, self.rate = end, rate
        self.time_datum = probe["time_datum"]
        self._set_acquisition_bounds(self.age_bounds, result, budget)
        return a, b

    def transport(self, finding, joint, result, size, budget):
        branches = finding["branches_by_law"]
        require(self.roots.keys() == branches.keys(), "GUARDED_EPOCH_WORLD_ROSTER")
        guaranteed_hit, earliest_hit = {}, {}
        for pin, alternatives in branches.items():
            budget.tick()
            early, sure = self.roots[pin]
            if not self.dates_constrain and any(band is not None for band in alternatives.values()):
                require(sure is not None and sure <= self.age_bounds[0], "UNRESOLVED_OBLIGATION",
                        "A possibly occupied physical world lacks a guaranteed hit by the earliest acquisition time")
            guaranteed_hit[pin] = None if sure is None else flow._wire(sure, budget)
            if self.requires_triggered_response:
                self.acquisition_windows[pin] = self._guard_window(pin, self.acquisition_bounds)
                earliest_hit[pin] = None if early is None else flow._wire(early, budget)

        # Every reading observes y - d at the same epoch. Only after forming that
        # joint inverse may the single shared shift be bounded independently of y.
        self.joint = joint
        possible, guaranteed = self._shift_preimages(self.shift, budget)
        result["guaranteed_hit_by_law"] = guaranteed_hit
        if self.requires_triggered_response:
            result["earliest_possible_hit_by_law"] = earliest_hit
            windows = {pin: guarded._wire(ages, budget) for pin, ages in self.acquisition_windows.items()}
            result["acquisition_age_window_by_law"] = windows
            size += len(canonical(earliest_hit, budget.limits)) + len(canonical(windows, budget.limits))
            require(size <= budget.limits.bytes, "BYTE_LIMIT", "Combined guard-conditioned acquisition windows")
        for field, regions in (("joint_epoch_preimage", joint), ("possible_terminal_preimage", possible),
                               ("guaranteed_terminal_preimage", guaranteed)):
            wires = []
            for band in regions:
                budget.tick()
                pair = guarded._wire(band, budget)
                # Rational wires use only unescaped ASCII. Charge the strings,
                # quotes, brackets and separators before retaining another pair.
                size += len(pair[0]) + len(pair[1]) + 8
                require(size <= budget.limits.bytes, "BYTE_LIMIT", "Combined acquisition and shifted terminal preimages")
                wires.append(pair)
            result[field] = wires
        return possible, guaranteed, size

    def _shift_preimages(self, shift, budget):
        possible, guaranteed = [], []
        if shift is not None:
            dmin, dmax = shift
            for lo, hi in self.joint:
                possible.append((budget.fraction(lo + dmin), budget.fraction(hi + dmax)))
                lower, upper = budget.fraction(lo + dmax), budget.fraction(hi + dmin)
                if lower <= upper:
                    guaranteed.append((lower, upper))
        return closed_intervals.union(possible), guaranteed

    def _acquisition_window(self, pin):
        return self.acquisition_windows[pin] if self.requires_triggered_response else self.acquisition_bounds

    def branch_transport(self, pin, possible, guaranteed, budget):
        ages = self._acquisition_window(pin)
        if ages == self.acquisition_bounds:
            return self.shift, possible, guaranteed
        shift = None if ages is None else self._date_shift(ages, budget)
        if shift != self.shift:
            possible, guaranteed = self._shift_preimages(shift, budget)
        return shift, possible, guaranteed

    def preserves_dates(self, pin):
        _, sure = self.roots[pin]
        return self.acquisition_bounds == self.age_bounds and sure is not None and sure <= self.age_bounds[0]

    def capture_fit(self, pin, axes, material):
        if self.requires_triggered_response or self.acquisition_bounds is not None:
            prior, _, channels, projection, _, _ = material
            bands = {name: {key: row[key] for key in ("preimage", "nominal_bands")}
                     for name, row in projection["channels"].items()}
            self.fit_inputs[pin] = (axes, prior, channels, bands)

    def point_mesh_capture(self):
        if self.requires_triggered_response:
            return self._capture_point_mesh
        return None

    def _capture_point_mesh(self, pin, early, mesh, rows, threshold, above):
        if early is not None and early <= self.age_bounds[1]:
            self.point_meshes[pin] = mesh, rows, threshold, above

    def _guard_endpoints(self, pin, latest, dimension, budget):
        (spans, forms), rows, threshold, above = self.point_meshes[pin]
        sign = flow.ONE if above else -flow.ONE
        for index, ((_, start, end, radius), row) in enumerate(zip(spans, rows, strict=True)):
            budget.tick()
            if start > latest:
                break
            for side, at in (("start", start), ("end", end)):
                if at > latest:
                    continue
                bound = closed_intervals.endpoint(row["nominal_" + side][int(above)])
                if budget.fraction(budget.fraction(sign * (bound - threshold)) - radius) < 0:
                    continue
                form = forms[at]
                constant = form.get(0, flow.ZERO)
                budget.tick(dimension)
                # An inward solver margin suffices for an inclusive physical hit.
                coefficients = tuple(-sign * form.get(i, flow.ZERO) for i in range(1, dimension + 1))
                limit = budget.fraction(budget.fraction(sign * (constant - threshold)) - radius)
                yield at, (coefficients, limit), {"row": index, "side": side}

    def _date_rows(self, lo, hi, budget):
        constant, coefficients = self.age_form
        return {("acquisition-date", "lower"): (tuple(-v for v in coefficients), budget.fraction(constant - lo)),
                ("acquisition-date", "upper"): (coefficients, budget.fraction(hi - constant))}

    def _certain_dates(self, cover, sure, ages, inverse, budget):
        dates = max(sure, ages[0]), ages[1]
        if not self.rate:
            return [dates] if closed_intervals.intersection(cover, inverse, budget) == cover else []
        # Every terminal component must land wholly in one inverse component at this date.
        shifts = [self._date_shift(ages, budget)]
        for lo, hi in cover:
            valid = []
            for lower, upper in inverse:
                left, right = budget.fraction(hi - upper), budget.fraction(lo - lower)
                if left <= right:
                    valid.append((left, right))
            shifts = closed_intervals.intersection(shifts, closed_intervals.union(valid), budget)
            if not shifts:
                break
        age_bands = []
        for band in shifts:
            t0, t1 = (budget.fraction(self.end - budget.fraction(d / self.rate)) for d in band)
            age_bands.append((min(t0, t1), max(t0, t1)))
        return closed_intervals.intersection(closed_intervals.union(age_bands), [dates], budget)

    def find_date_witness(self, pin, cover, budget):
        return self._find_date_witness(pin, cover, self._acquisition_window(pin), self.joint, budget)

    def _find_date_witness(self, pin, cover, ages, inverse, budget):
        if pin not in self.fit_inputs or ages is None or not cover or not inverse:
            return None
        _, sure = self.roots[pin]
        whole_targets = self._certain_dates(cover, sure, ages, inverse, budget) if sure is not None and sure <= ages[1] else []
        if not whole_targets and pin not in self.point_meshes:
            return None
        axes, prior, channels, bands = self.fit_inputs[pin]
        original_bands = {name: (response, coupled_history_attainment.safe_bands(bands[name]["preimage"], response, budget))
                          for name, (response, _) in channels.items()}
        constant, coefficients = self.age_form

        def solve(targets, hit, constraints=()):
            for lo, hi in targets:
                budget.tick()
                lo = max(lo, hit)
                if lo > hi:
                    continue
                rows = (*prior.values(), *self._date_rows(lo, hi, budget).values(), *constraints)
                witness = subset_witness(rows, len(axes), original_bands, original_bands, budget)
                if witness is not None:
                    indices, point = witness
                    date = constant
                    for coefficient, value in zip(coefficients, point, strict=True):
                        date = budget.fraction(date + budget.fraction(coefficient * value))
                    return {"age": flow._wire(date, budget), "point": forward_worlds._point(axes, point, budget),
                            "branches": indices, "hit_by": flow._wire(hit, budget)}
            return None

        if whole_targets:
            witness = solve(whole_targets, sure)
            if witness is not None:
                return witness
        if pin in self.point_meshes:
            targets = self._certain_dates(cover, ages[0], ages, inverse, budget)
            if targets:
                for hit, constraint, endpoint in self._guard_endpoints(pin, targets[-1][1], len(axes), budget):
                    witness = solve(targets, hit, (constraint,))
                    if witness is not None:
                        return {**witness, "guard_endpoint": endpoint}
        return None

    def reading_conflict(self, result, readings, covers, budget):
        status = "compatible" if result["fit_status"] == "inhabited" else "unresolved"
        result.update(reading_conflict_status=status, individual_epoch_witnesses={})
        if result["fit_status"] != "excluded" or len(readings) < 2 or not any(covers.values()):
            return
        # Aliases of the same law share its earlier readings and physical path.
        worlds = {}
        for name, world in sorted(result["worlds"].items()):
            budget.tick()
            worlds.setdefault(world["dynamics"], name)
        witnesses = {}
        total_bytes = 0
        for name, reading in sorted(readings.items()):
            budget.tick()
            lo, hi = max(self.age_bounds[0], reading.date[0]), min(self.age_bounds[1], reading.date[1])
            if lo > hi:
                return
            for pin, world in worlds.items():
                budget.tick()
                ages = self._guard_window(pin, (lo, hi))
                witness = self._find_date_witness(pin, covers[pin], ages, reading.preimage, budget)
                if witness is not None:
                    witnesses[name] = {"world": world, **witness}
                    total_bytes += len(canonical({name: witnesses[name]}, budget.limits))
                    require(total_bytes <= budget.limits.bytes, "BYTE_LIMIT", "Isolated acquisition reading witnesses")
                    break
            else:
                return
        result.update(reading_conflict_status=INDIVIDUAL_CONFLICT, individual_epoch_witnesses=witnesses)

    def condition_date_cover(self, pin, cover, size, budget, *, inhabited=False):
        """Return a strictly tighter relaxed date union, including an empty union for exclusion."""
        if pin not in self.fit_inputs:
            return None
        ages = self._acquisition_window(pin)
        regions, wires, _ = self._project_dates(cover, ages, size, budget)
        require(regions, "GUARDED_EPOCH_AGE_FIT")
        if inhabited and len(regions) == 1 and regions[0][0] == regions[0][1]:
            return None
        axes, prior, channels, bands = self.fit_inputs[pin]
        responses = {name: response for name, (response, _) in channels.items()}
        outer = {name: row["nominal_bands"] for name, row in bands.items()}
        clock = Response((), *self.age_form, ages, flow.ZERO, flow.ZERO)
        certificates, used = [], self.date_certificate_bytes
        raw_regions = []
        for lo, hi in regions:
            rows = prior | self._date_rows(lo, hi, budget)
            branches, excluded = [], []
            for selected, labels, certificate in project_branches(rows, len(axes), clock, responses, outer, budget):
                branch = {"bands": selected, "row_labels": labels}
                if "multipliers" in certificate:
                    weights = certificate["multipliers"]
                    excluded.append({**branch, "multipliers": weights})
                    accounting = {"multipliers": [flow._wire(q, budget) for q in weights]}
                else:
                    branches.append({**branch, "projection": certificate})
                    raw_regions.append(tuple(certificate[side][0] for side in ("lower", "upper")))
                    accounting = {}
                    for side, (value, point, weights) in certificate.items():
                        accounting[side] = [flow._wire(q, budget) for q in (value, *point, *weights)]
                used += len(canonical({"bands": selected, **accounting}, budget.limits))
                require(used <= budget.limits.bytes, "BYTE_LIMIT", "Combined acquisition date certificates")
            certificates.append({"branches": branches, "exclusions": excluded, "channels": bands})
        retained = closed_intervals.union(raw_regions)
        if retained == regions:
            return None
        require(closed_intervals.intersection(regions, retained, budget) == retained and (retained or not inhabited),
                "GUARDED_EPOCH_AGE_FIT")
        if retained:
            self.date_refinements[pin] = {"method": "outer-affine-date-projection/v1", "tested_date_regions": wires,
                                          "retained_date_regions": [guarded._wire(band, budget) for band in retained]}
        else:
            self.date_exclusions[pin] = {"method": "outer-affine-date-infeasibility/v1", "tested_date_regions": wires}
        self.date_certificates[pin] = (tuple(rows), certificates)
        self.date_certificate_bytes = used
        return retained

    def _date_shift(self, band, budget):
        first, last = (budget.fraction(self.rate * budget.fraction(self.end - t)) for t in band)
        return min(first, last), max(first, last)

    def terminal_cover_at_dates(self, dates, budget):
        def translated(dmin, dmax):
            for lo, hi in self.joint:
                yield budget.fraction(lo + dmin), budget.fraction(hi + dmax)

        return _merge_interval_streams((translated(*self._date_shift(band, budget)) for band in dates), 0, budget)[0]

    def _readout(self, dates, terminal, size, budget):
        """Enclose the common physical value sampled at the retained clock coordinates."""
        budget.tick(len(self.joint))
        ends = tuple(hi for _, hi in self.joint)

        def readings_at(dmin, dmax):
            shifted = ((budget.fraction(lo - dmax), budget.fraction(hi - dmin)) for lo, hi in terminal)
            for lo, hi in _merged_bands(shifted, budget):
                budget.tick(1 + len(ends).bit_length())
                i = bisect_left(ends, lo)
                while i < len(ends) and self.joint[i][0] <= hi:
                    budget.tick()
                    left, right = self.joint[i]
                    yield max(lo, left), min(hi, right)

        # Keep each date/terminal pairing within a single original dynamics law.
        return _merge_interval_streams(
            (readings_at(*self._date_shift(band, budget)) for band in dates),
            size, budget)

    def _inverse_dates(self, terminal, starts, ends, ages, shift, budget):
        # Only components intersecting the possible acquisition state can supply a date.
        if not starts:
            return
        low, high = terminal
        budget.tick(2 * (1 + len(starts).bit_length()))
        i = bisect_left(ends, budget.fraction(low - shift[1]))
        j = bisect_right(starts, budget.fraction(high - shift[0]))
        if i >= j:
            return
        if not self.rate:
            yield ages
            return
        # Traversing in this order gives nondecreasing dates even for negative rates.
        indices = range(i, j) if self.rate > 0 else range(j - 1, i - 1, -1)
        for k in indices:
            budget.tick()
            first = max(shift[0], budget.fraction(low - ends[k]))
            last = min(shift[1], budget.fraction(high - starts[k]))
            require(first <= last, "GUARDED_EPOCH_AGE_INVERSE")
            t0, t1 = (budget.fraction(self.end - budget.fraction(d / self.rate)) for d in (first, last))
            yield min(t0, t1), max(t0, t1)

    def _project_dates(self, cover, ages, size, budget):
        if ages is None:
            return [], [], 2
        key = tuple(cover), ages
        if key not in self.date_projections:
            shift = self._date_shift(ages, budget)
            budget.tick(len(self.joint))
            starts = tuple(lo for lo, _ in self.joint)
            ends = tuple(hi for _, hi in self.joint)
            streams = (self._inverse_dates(band, starts, ends, ages, shift, budget) for band in cover)
            self.date_projections[key] = _merge_interval_streams(streams, size, budget)
        return self.date_projections[key]

    def fitted_dates(self, covers, result, size, budget, *, terminal_covers=None):
        support = {"semantics": "outer-enclosure", "time_datum": self.time_datum,
                   "window_end": flow._wire(self.end, budget), "rate_per_second": flow._wire(self.rate, budget)}
        size += len(canonical(support, budget.limits))
        by_law, before = {}, {}
        for pin, cover in covers.items():
            budget.tick()
            before[pin] = [guarded._wire(band, budget) for band in cover]
            size += len(canonical({pin: before[pin]}, budget.limits))
            require(size <= budget.limits.bytes, "BYTE_LIMIT", "Combined paired acquisition support")
            if pin in self.date_exclusions:
                by_law[pin] = [], [], 2
            elif pin in self.date_refinements:
                wires = self.date_refinements[pin]["retained_date_regions"]
                regions = closed_intervals.components(wires)
                by_law[pin] = regions, wires, len(canonical(wires, budget.limits))
            else:
                by_law[pin] = self._project_dates(cover, self._acquisition_window(pin), size, budget)
            size += len(pin) + 6 + by_law[pin][2]
            require(size <= budget.limits.bytes, "BYTE_LIMIT", "Combined per-law acquisition date regions")
        result["joint_acquisition_support"] = {**support, "terminal_cover_by_law": before}
        if self.dates_constrain:
            result["acquisition_witness_by_law"] = self.date_witnesses
            result["acquisition_date_exclusions_by_law"] = self.date_exclusions
            result["acquisition_date_refinements_by_law"] = self.date_refinements
        projection = "acquisition_age"
        size = self._publish_projection(projection, by_law, result, size, budget)
        if self.result_format == READOUT_RESULT:
            require(terminal_covers is not None and terminal_covers.keys() == by_law.keys(), "GUARDED_EPOCH_WORLD_ROSTER")
            acquired, cache = {}, {}
            for pin, (dates, _, _) in by_law.items():
                budget.tick()
                key = tuple(dates), tuple(terminal_covers[pin])
                if key not in cache:
                    cache[key] = self._readout(*key, size, budget)
                acquired[pin] = cache[key]
                size += len(pin) + 6 + acquired[pin][2]
                require(size <= budget.limits.bytes, "BYTE_LIMIT", "Combined per-law acquisition state regions")
            self._publish_projection("acquisition_state", acquired, result, size, budget)
            for prefix in EXACT_PROJECTIONS:
                result[f"exact_{prefix}_regions"] = _exact_projection(result, prefix, budget)

    @staticmethod
    def _publish_projection(prefix, by_law, result, size, budget):
        result[prefix + "_regions_by_law"] = {pin: row[1] for pin, row in by_law.items()}
        missing = dict.fromkeys((prefix + "_regions", prefix + "_bounds"))
        for world in result["worlds"].values():
            budget.tick()
            _, wires, used = by_law[world["dynamics"]]
            require(bool(wires) == (world["fit_status"] != "excluded"), "GUARDED_EPOCH_AGE_FIT")
            if world["fit_status"] == "inhabited":
                fields = _projection_fields(prefix, wires)
                size += used + len(wires[0][0]) + len(wires[-1][1]) + 64
                require(size <= budget.limits.bytes, "BYTE_LIMIT", "Combined named-world acquisition projections")
                world.update(fields)
            else:
                world.update(missing)
        if result["fit_status"] == "inhabited":
            streams = {tuple(regions): regions for regions, _, _ in by_law.values()}
            _, combined, used = _merge_interval_streams(streams.values(), size, budget)
            fields = _projection_fields(prefix, combined)
            size += used + len(combined[0][0]) + len(combined[-1][1]) + 64
            require(size <= budget.limits.bytes, "BYTE_LIMIT", "Combined acquisition projection publication")
            result.update(fields)
        else:
            result.update(missing)
        return size


def evaluate_source(value, store, request, *, budget=None, materials=None):
    return observations._evaluate_observations(value, store, request, budget=budget, materials=materials, epoch=_OriginalTargetEpoch())
