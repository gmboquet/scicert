"""Dated forecast-only spin-up for the native four-store catchment study.

One registered history per site. Certified pointwise weather envelopes
and timed boundary volumes are distinct from calendar means. A gap never
selects a dry state. All parameter alternatives use their own transition.
"""
from bisect import bisect_right
from fractions import Fraction as Q

from scicert.core.codec import raw_digest
from ..ast import LanguageError
from . import encoded, forecast_conditions as conditions
from .forecast_data import STORES, _identity, _need, _pin, _quantity, _rows, _stamp
from .forecast_dynamics import _project
from .forecast_generator import bounded_step, derive
from .forecast_polynomial import OpenBound

RESTARTS = ("site", "state_at", "kind", "discharge_sites", "information_cut", "available_at",
            *(s+"_m" for s in STORES), *(s+"_error_m" for s in STORES),
            "state_sha256", "bounds_sha256", "restart_sha256", "design_sha256")
HISTORY = ("site", "start", "end", "kind", "discharge_sites", "information_cut", "available_at",
           "rain_m_s", "pet_m_s", "rain_error_m_s", "pet_error_m_s",
           "upstream_m3", "release_m3", "withdrawal_m3",
           "upstream_error_m3", "release_error_m3", "withdrawal_error_m3",
           "upstream_role", "upstream_site", "permission_sha256", "rain_sha256", "pet_sha256", "upstream_sha256",
           "operation_sha256", "bounds_sha256", "design_sha256")
FORWARD = ("site", "opening_at", "information_cut", "available_at", "potential_evaporation_m_s",
           "precipitation_error_m_s", "potential_evaporation_error_m_s", "bounds_sha256", "design_sha256")


def _unavailable(row, basin, cut):
    _need(row["design_sha256"] == basin["origin"]["design"], "Wrong regional design")
    missing = None
    for key, value in row.items():
        if key.endswith("_sha256"):
            if value == "-":
                missing = missing or "missing_"+key[:-7]
            else:
                _pin(value)
    info, ready = _stamp(row["information_cut"]), _stamp(row["available_at"])
    _need(info <= ready, "Input availability precedes information cutoff")
    if ready > cut:
        return "late_original"
    return missing


def _state(row, stamp, ungauged):
    kind = row["kind"]
    _need(kind in {"physical", "regional_model", "local_discharge"}, "Unknown state evidence")
    _need(not ungauged or kind != "local_discharge", "No local discharge restart in ungauged mode")
    if kind != "regional_model":
        _need(stamp <= _stamp(row["information_cut"]), "Snapshot uses future observations")
    center = {s: _quantity(row[s+"_m"]) for s in STORES}
    errors = {s: _quantity(row[s+"_error_m"]) for s in STORES}
    _need(any(center.values()) or any(errors.values()) or kind == "physical",
          "An exactly dry restart needs physical observations")
    return center, sum(errors.values(), Q(0))


def _controls(row, ungauged):
    _need(row["kind"] in {"observed", "issued", "reviewed_gap"}, "Unknown antecedent forcing support")
    if row["kind"] == "observed":
        _need(_stamp(row["end"]) <= _stamp(row["information_cut"]), "Future observed antecedent forcing")
    role = row["upstream_role"]
    _need(role in {"none", "modeled", "permitted_upstream", "local_discharge"},
          "Unknown upstream evidence")
    _need(not ungauged or role != "local_discharge", "Local discharge in ungauged history")
    w = {"precipitation": _quantity(row["rain_m_s"]), "potential_evaporation": _quantity(row["pet_m_s"])}
    e = {"precipitation": _quantity(row["rain_error_m_s"]),
         "potential_evaporation": _quantity(row["pet_error_m_s"])}
    if row["kind"] == "reviewed_gap":
        _need(e["precipitation"] > 0 or e["potential_evaporation"] > 0,
              "A gap needs a nontrivial independently bounded rate envelope")
        if w["precipitation"] == 0:
            _need(e["precipitation"] > 0, "A weather gap cannot assert exact dry conditions")
    volumes = tuple(_quantity(row[k+"_m3"]) for k in ("upstream", "release", "withdrawal"))
    widths = tuple(_quantity(row[k+"_error_m3"]) for k in ("upstream", "release", "withdrawal"))
    _need(role != "none" or volumes[0] == widths[0] == 0, "Missing upstream role")
    return w, e, volumes, widths


def _step(model, parameters, generator, start, seconds, maximum, weather, work):
    """Reject unsupported steps. A projection is charged at every substep."""
    x = start
    numerical = projected = net = Q(0)
    while seconds:
        h = min(seconds, maximum)
        while True:
            w = dict(weather, duration=Q(h))
            work[0] += getattr(model, "stages", 1)
            _need(work[0] <= 40_000_000, "Antecedent integration exceeds 40 million attempted steps")
            try:
                operator = generator.segment(w)
                witness, radius = bounded_step(model, parameters, x, w, operator)
                break
            except LanguageError as exc:
                if exc.code != "StepTooLong" or h == 1:
                    raise
                h //= 2
        numerical += radius
        x, change = _project(witness.closing, generator.capacity)
        projected += sum(map(abs, change.values()), Q(0))
        net += sum(change.values(), Q(0))
        seconds -= h
    return x, numerical, projected, net


def _advance(model, basin, scenario, generator, previous, controls, span, maximum, work):
    weather, widths, (up, release, withdrawal), errors = controls
    x, numerical, projected, signed = _step(model, scenario["parameters"], generator, previous["opening"],
                                            span, maximum, weather, work)
    terms = previous["terms"].copy()
    terms["integration_m"] += numerical
    terms["projection_m"] += projected
    for k in widths:
        terms[k+"_m"] += span * widths[k] * generator.weather_norms[k]
    # Signed end-of-slab impulses in m3. Enforce the withdrawal limit
    # against the smallest supported channel, after the two deliveries.
    area = basin["area"]
    x = conditions.jump(x, sum(terms.values()), area, (up, release, withdrawal), errors)
    terms["boundary_m"] += sum(errors, Q(0))/area
    # Only the channel changed at the boundary. Round outwards on
    # accumulated allowances to keep long heterogeneous histories finite.
    x, change = _project(x, generator.capacity)
    terms["projection_m"] += sum(map(abs, change.values()), Q(0))
    scale = 1 << 96
    for name, value in terms.items():
        terms[name] = Q(-(-value * scale // 1), scale)
    net = previous["signed_projection_m"]+signed+sum(change.values(), Q(0))
    return {"opening": x, "terms": terms, "signed_projection_m": Q(round(net*scale), scale),
            "signed_projection_rounding_error_m": previous["signed_projection_rounding_error_m"]+Q(1, 2*scale)}


def _start(center, radius):
    return dict(opening=dict(center), signed_projection_m=Q(0), signed_projection_rounding_error_m=Q(0),
                terms=dict(snapshot_m=radius, projection_m=Q(0), integration_m=Q(0),
                           precipitation_m=Q(0), potential_evaporation_m=Q(0), boundary_m=Q(0)))


class Histories:
    """Monotone deadline sweep with one cache per basin.

    Cache only completed slabs. A missing original can become usable
    on the next deadline. A selected restart starts a new independent
    spin-up even if earlier evidence was incomplete.
    """

    def __init__(self, model, basins, data, config, ungauged):
        self.model, self.basins, self.ungauged = model, basins, ungauged
        self.spinup = config["spinup_seconds"]
        self.maximum = config["maximum_step_seconds"]
        from .forecast_regional import _stations
        self.network, _ = _stations(data["partitions"])
        self.work = [0]
        self.starts = {site: {} for site in basins}
        self.slabs = {site: {} for site in basins}
        self.cache, self.generators = {}, {}
        self.conditioned = "masks" in data
        headers = conditions.columns() if self.conditioned else {}
        self.forward_header = headers.get("checkpoints", FORWARD)
        for row, line in _rows(data["restarts"], headers.get("restarts", RESTARTS), 200000):
            site, t = row["site"], _stamp(row["state_at"])
            _need(site in basins and t not in self.starts[site], "Unknown site or duplicate restart")
            self.starts[site][t] = row, line
        self.times = {site: sorted(xs) for site, xs in self.starts.items()}
        last = {}
        for row, line in _rows(data["antecedent"], headers.get("antecedent", HISTORY), 1000000):
            site, a, b = row["site"], _stamp(row["start"]), _stamp(row["end"])
            _need(site in basins and last.get(site, 0) <= a < b, "Unknown, overlapping or unsorted antecedent")
            self.slabs[site][a] = b, row, line
            last[site] = b

    def _ancestry(self, site, row):
        """No hidden discharge history outside the predeclared regional fit and explicit assisted observations."""
        raw = row["discharge_sites"]
        sites = [] if raw == "-" else raw.split("|")
        _need(len(sites) == len(set(sites)), "Repeated discharge ancestor")
        origin = self.basins[site]["origin"]
        selected = set(origin["training_sites"]) | set(origin["selection_sites"]) | set(origin["calibration_sites"])
        role = row.get("upstream_role", row["kind"])
        if role == "permitted_upstream":
            _need(not self.ungauged, "Connected gauge readings require the assisted lane")
            _need(row["upstream_site"] in sites, "Declare the upstream discharge ancestor")
            selected.add(row["upstream_site"])
        if role == "local_discharge":
            _need(not self.ungauged and site in sites, "Declare the local discharge ancestor in assisted mode")
            selected.add(site)
        if role == "physical":
            _need(not sites, "Physical restart cannot use discharge history")
        _need(set(sites) <= selected, "Undeclared discharge ancestor in state or forcing")
        for name in sites:
            source = self.network.get(_identity(name))
            _need(source is not None and source[0] == name and source[2] <= _stamp(row["information_cut"]),
                  "Unknown or unavailable discharge ancestor")

    def _restart(self, site, t, cutoff):
        basin = self.basins[site]
        row, line = self.starts[site][t]
        if row["kind"] == "local_discharge":
            _need(not self.ungauged, "No local discharge restart in ungauged mode")
        if self.model.initial_state == "physical_snapshot_only" and row["kind"] != "physical":
            return None, "restart_requires_physical_observation"
        missing = _unavailable(row, basin, cutoff)
        if missing:
            return None, "restart_"+missing
        if any(row[s+suffix] == "-" for s in STORES for suffix in ("_m", "_error_m")):
            return None, "restart_missing_storage"
        self._ancestry(site, row)
        opening, radius = _state(row, t, self.ungauged)
        if self.conditioned:
            conditions.support(row, basin)
            if row["swe_m"] == "-" or row["swe_error_m"] == "-":
                return None, "restart_missing_snow_inventory"
        alternatives = {}
        for name, scenario in basin["alternatives"].items():
            if opening["soil"] > scenario["parameters"]["capacity"]:
                return None, "restart_above_capacity:"+name
            alternatives[name] = _start(opening, radius)
            if self.conditioned:
                alternatives[name]["snow"] = conditions.pack(row)
        controls = [self.model.solver, self.model.initial_state, self.maximum, self.spinup]
        seed = raw_digest(encoded([self.model.source_sha256, basin["origin"]["parameters_sha256"], line, controls]))
        return dict(start=t, end=t, ready=max(basin["available_at"], _stamp(row["available_at"])),
                    through=_stamp(row["information_cut"]), restart=line, digest=seed, count=0, gaps=0,
                    assisted=row["kind"] == "local_discharge", upstream=False, states=alternatives), None

    def _transfer(self, site, prev, end, row, line):
        basin = self.basins[site]
        self._ancestry(site, row)
        if self.conditioned:
            conditions.support(row, basin)
            for field in conditions.CONTROL + conditions.SNOW + conditions.SIDE:
                if row[field] == "-":
                    raise OpenBound("missing_antecedent_"+field)
        controls = _controls(row, self.ungauged)
        role, gauge = row["upstream_role"], row["upstream_site"]
        if role == "permitted_upstream":
            source = self.network.get(_identity(gauge))
            _need(source is not None and source[0] == gauge and gauge not in self.basins
                  and _identity(source[1]) == _identity(basin["origin"]["partition"])
                  and source[2] <= _stamp(row["information_cut"]),
                  "Unregistered, disconnected, late or held-site upstream reading")
        else:
            _need(gauge == (site if role == "local_discharge" else "-"), "Unexpected upstream gauge")
        if role in {"permitted_upstream", "local_discharge"}:
            _need(end <= _stamp(row["information_cut"]), "Future upstream gauge observation")
        states = {}
        for name, scenario in basin["alternatives"].items():
            k = site, name
            if k not in self.generators:
                self.generators[k] = derive(self.model, scenario["parameters"])
            previous, span = prev["states"][name], end-prev["end"]
            driving = controls
            if self.conditioned:
                w, e, volumes, widths = controls
                snow, rain, radius = conditions.snow(previous["snow"], w["precipitation"],
                                                      e["precipitation"], row, span)
                driving = (dict(w, precipitation=rain), dict(e, precipitation=radius),
                           *conditions.lateral(row, volumes, widths))
            states[name] = _advance(self.model, basin, scenario, self.generators[k], previous,
                                    driving, span, self.maximum, self.work)
            if self.conditioned:
                states[name]["snow"] = snow
        return {**prev, "end": end, "ready": max(prev["ready"], _stamp(row["available_at"])),
                "through": max(prev["through"], _stamp(row["information_cut"])),
                "count": prev["count"]+1, "gaps": prev["gaps"]+int(row["kind"] == "reviewed_gap"),
                "digest": raw_digest(encoded([prev["digest"], line])),
                "assisted": prev["assisted"] or row["upstream_role"] == "local_discharge",
                "upstream": prev["upstream"] or row["upstream_role"] == "permitted_upstream", "states": states}

    def opening(self, site, issue, cutoff, forward, line):
        basin = self.basins[site]
        if basin["unavailable"]:
            return None, basin["unavailable"][0]
        _need(_stamp(forward["opening_at"]) == issue and forward["site"] == site, "Wrong forecast bounds")
        missing = _unavailable(forward, basin, cutoff)
        if missing:
            return None, "forward_"+missing
        if self.conditioned:
            conditions.support(forward, basin)
            try:
                schedule = conditions.schedule(forward, basin)
            except OpenBound as exc:
                return None, "forward_"+str(exc)
        starts = self.times[site]
        pos = bisect_right(starts, issue)-1
        if pos < 0:
            return None, "missing_dated_restart"
        t = starts[pos]
        if issue-t < self.spinup:
            return None, "insufficient_antecedent_span"
        current = self.cache.get(site)
        if not current or current["start"] != t or current["end"] > issue or current["ready"] > cutoff:
            current, reason = self._restart(site, t, cutoff)
            if reason:
                return None, reason
        while current["end"] < issue:
            block = self.slabs[site].get(current["end"])
            if block is None:
                return None, "missing_antecedent_interval"
            end, row, digest = block
            if end > issue:
                return None, "split_antecedent_at_deadline"
            missing = _unavailable(row, basin, cutoff)
            if missing:
                return None, "antecedent_"+missing
            try:
                current = self._transfer(site, current, end, row, digest)
            except OpenBound as exc:
                return None, "antecedent_bound_open:"+str(exc)
            except LanguageError as exc:
                if exc.code not in ("StepTooLong", "InvalidDomain"):
                    raise
                return None, "antecedent_"+exc.code
            self.cache[site] = current
        when = max(current["ready"], _stamp(forward["available_at"]))
        if when > cutoff:
            return None, "late_regional_inputs"
        assisted = current["assisted"] or basin["origin"]["uses_connected_holdouts"]
        mode = "local_discharge" if assisted else "permitted_upstream" if current["upstream"] else "model_only"
        checkpoint = dict(assistance=mode, available_at=when, opening_at=issue, row_sha256=line,
                          information_cut=max(current["through"], basin["available_at"], _stamp(forward["information_cut"])),
                          opening_sha256=current["digest"], restart_sha256=current["restart"],
                          restart_at=t, intervals=current["count"], bridged_intervals=current["gaps"],
                          setting=basin["origin"]["assistance_mode"], scenarios=current["states"])
        if self.conditioned:
            checkpoint.update(schedule=schedule, mask_sha256=forward["mask_sha256"])
        return checkpoint, None
