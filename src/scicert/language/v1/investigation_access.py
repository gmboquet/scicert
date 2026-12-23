"""Original slots and time restrictions for a compiled investigation.

Only the independent host has the inventory, journal, signing policy and
physical reader. An authored program can select an opaque slot, never a path.
"""
from __future__ import annotations

from copy import deepcopy
from dataclasses import asdict, dataclass
from graphlib import CycleError
import re

from scicert.core.errors import VerificationError, require
from .investigation_forms import insist


# Roles are upper bounds. A development-only original cannot feed prediction.
USES = {"fixed": "predict", "initial": "predict", "issue": "predict", "fit": "predict",
        "score": "validate", "confirm": "confirm"}
PRIVATE = {"validate", "confirm"}
MODES = {"authenticated", "archive_proxy"}
OPERATIONS = {"original", "transform", "impute", "fit", "select", "alias", "checkpoint"}


def read_slots(op, fields, roles, arguments):
    if op == "source":
        role, keys = fields["role"], ("asset",)
    elif op == "timeline":
        role, keys = "fixed", ("schedule",)
    elif op == "region":
        role, keys = "fixed", ("geometry",)
    elif op == "sensor":
        role, keys = roles[0], ("calibration", "errors")
    elif op == "assess":
        private = set(roles) & {"score", "confirm"}
        insist(len(private) == 1, "EFFECT", "separate scoring and confirmation assessments",
               arguments["observations"])
        role, keys = next(iter(private)), ("groups", "reference")
    else:
        return []
    use = fields.get("use", USES[role])
    if "use" in fields:
        insist(use == USES[role] or (use == "develop" and USES[role] == "predict"),
               "EFFECT", f"role {role} cannot grant {use}", arguments["use"])
    for field in keys:
        insist(re.fullmatch(r"[A-Za-z0-9._-]{1,128}", fields[field]), "EFFECT",
               f"declare an opaque slot for {op}.{field}", arguments[field])
    return [{"field": key, "slot": fields[key], "role": role, "use": use} for key in keys]


@dataclass(frozen=True)
class Timing:
    """Signed slot metadata in UTC seconds. Valid time may extend beyond issue."""
    event_at: int | None = None
    valid_from: int | None = None
    valid_until: int | None = None
    published_at: int | None = None
    version_at: int | None = None
    receipt: str | None = None
    delivered_at: int | None = None
    operation: str = "original"
    parents: tuple[str, ...] = ()

    def __post_init__(self):
        require(type(self.parents) is tuple and len(self.parents) <= 4096
                and all(type(p) is str for p in self.parents) and len(set(self.parents)) == len(self.parents)
                and self.operation in OPERATIONS and (self.operation == "original") == (not self.parents),
                "INVESTIGATION_LINEAGE")
        require(self.receipt is None or self.receipt in MODES, "INVESTIGATION_RECEIPT")
        require(all(v is None or _time(v) for k, v in asdict(self).items()
                    if k not in {"receipt", "operation", "parents"}), "INVESTIGATION_CLOCK")

    def body(self):
        return {**asdict(self), "parents": list(self.parents)}


def _time(t):
    return type(t) is int and 0 <= t < 2**63


def _selection(graph, cutoff):
    """Bind one declared contract per original before collapsing repeated reads."""
    slots, contracts = {}, {}
    for node in graph["nodes"]:
        # Sensor and observation metadata describe the sampled original, not
        # the timestamps of the instrument's own calibration or error files.
        contract = node.get("measurement") if node["operation"] in {"source", "timeline"} else None
        if contract is not None:
            require(contract["issue_utc_s"] == cutoff, "INVESTIGATION_ISSUE",
                    "The declared issue must equal the host decision cutoff")
        for read in node["reads"]:
            key = read["slot"]
            require(contracts.setdefault(key, contract) == contract, "INVESTIGATION_SLOT_CONTRACT",
                    f"Slot {key} has conflicting measurement schedules")
            slots[key] = read
    return slots, {key: value for key, value in contracts.items() if value is not None}


def _timing(asset, timing, cutoff, allow_archive, measurement=None):
    clocks = {k: getattr(timing, k) for k in
              ("event_at", "valid_from", "valid_until", "published_at", "version_at")}
    clocks.update({k: getattr(asset, k) for k in ("acquired_at", "available_at", "received_at", "cutoff")})
    problems = {"missing_" + key for key, value in clocks.items() if not _time(value)}
    if not asset.version:
        problems.add("missing_version")
    if timing.receipt is None:
        problems.add("missing_receipt_kind")
    if timing.receipt == "archive_proxy" and not allow_archive:
        problems.add("archive_proxy")
    earliest = 0
    if measurement is not None:
        # An event is the issuance of a forecast, but the end of the support
        # for an actual reading. Future forecast validity is not a future read.
        for field, expected in (("event_at", "event_utc_s"), ("valid_from", "start_utc_s"),
                                ("valid_until", "stop_utc_s")):
            if clocks[field] is not None and clocks[field] != measurement[expected]:
                problems.add("declared_" + field + "_mismatch")
        earliest = measurement["available_utc_s"]
        for field, stamp in (("availability", asset.available_at), ("receipt", asset.received_at),
                             ("delivery", timing.delivered_at)):
            if _time(stamp) and stamp < earliest:
                problems.add(field + "_before_declared_availability")
        if (_time(asset.available_at) and timing.delivered_at is not None
                and timing.delivered_at < asset.available_at):
            problems.add("delivery_before_availability")
    if any(not _time(t) for t in clocks.values()):
        return problems, None
    if timing.valid_from > timing.valid_until:
        problems.add("invalid_valid_time")
    if asset.cutoff != cutoff:
        problems.add("wrong_cutoff")
    if (timing.event_at > timing.published_at or asset.acquired_at > asset.received_at or timing.version_at > timing.published_at
            or timing.published_at > asset.received_at):
        problems.add("inconsistent_chronology")
    if timing.delivered_at is not None and timing.delivered_at < asset.received_at:
        problems.add("delivery_before_receipt")
    latest = max(earliest, timing.version_at, timing.published_at, asset.acquired_at, asset.available_at,
                 asset.received_at, timing.delivered_at or 0)
    if latest > cutoff:
        problems.add("after_cutoff")
    return problems, latest


@dataclass(frozen=True)
class Availability:
    slots: frozenset[str] = frozenset()
    roles: frozenset[str] = frozenset()
    stages: frozenset[str] = frozenset({"develop", "predict", "validate", "confirm"})
    latest: int | None = None
    exclusions: frozenset[str] = frozenset()
    proxy: bool = False

    @classmethod
    def combine(cls, inputs):
        values = tuple(inputs)
        known = [a.latest for a in values if a.slots]
        return cls(frozenset().union(*(a.slots for a in values)),
                   frozenset().union(*(a.roles for a in values)),
                   cls.stages.intersection(*(a.stages for a in values)),
                   max(known) if known and None not in known else None,
                   frozenset().union(*(a.exclusions for a in values)), any(a.proxy for a in values))

    def report(self):
        return {"slots": sorted(self.slots), "roles": sorted(self.roles), "permitted": sorted(self.stages),
                "latest_required_at": self.latest, "exclusions": sorted(self.exclusions),
                "archive_proxy": self.proxy, "read_authorized": False}


class InvestigationInputs:
    """Evaluator-owned selection. Keep this object and its reports outside the proposer."""

    def __init__(self, source, *, claim, proposer, evaluator, assets, timing, cutoff,
                 assessment_cutoff, dependencies=(), allow_archive=False):
        from scicert.campaign.input_custody import Asset, InputInventory, Requirement
        from .compiler import digest
        from .scheduler import schedule_investigation

        require(_time(cutoff) and _time(assessment_cutoff) and cutoff <= assessment_cutoff
                and type(allow_archive) is bool, "INVESTIGATION_CUTOFF")
        from itertools import islice
        from .modules import MAX_MODULES, source_digest

        if isinstance(dependencies, (bytes, str)):
            raise TypeError("Supply an iterable of original dependency bytes")
        originals = tuple(islice(dependencies, MAX_MODULES))
        plan = schedule_investigation(source, dependencies=originals)
        self._edit_modules = [source_digest(source), *map(source_digest, originals)]
        graph = plan["graph"]
        slots, self._measurements = _selection(graph, cutoff)
        require(slots and assets.keys() <= slots.keys() and timing.keys() <= slots.keys()
                and all(type(t) is Timing for t in timing.values())
                and all(type(a) is Asset for a in assets.values()), "INVESTIGATION_SLOTS")
        self._slots, self._evaluator = slots, evaluator
        # Only the measurement itself has a retrospective selection deadline.
        # The timeline, predictors and instrument metadata retain their cutoffs.
        self._fit_cutoffs = {key: item["fit_utc_s"] for key, item in self._measurements.items()
                             if "fit_utc_s" in item}
        require(all(slots[key]["field"] == "asset" and slots[key]["role"] == "fit"
                    and slots[key]["use"] == "develop" and cutoff < deadline
                    for key, deadline in self._fit_cutoffs.items()), "INVESTIGATION_FIT_SCOPE")
        self._assets = {k: assets.get(k, Asset()) for k in slots}
        self._timing = {k: timing.get(k, Timing()) for k in slots}
        self._cutoff, self._assessment_cutoff = cutoff, assessment_cutoff
        self._archive = allow_archive
        self._graph, self._compilation = graph["identity"], plan["compilation"]
        self._manifest = {
            "format": "scicert-investigation-custody/1", "graph": self._graph,
            "compilation": self._compilation, "cutoff": cutoff, "assessment_cutoff": assessment_cutoff,
            "archive": allow_archive, "clocks": {k: t.body() for k, t in self._timing.items()},
            "originals": {k: digest(a.body()) for k, a in self._assets.items()},
        }
        if self._measurements:
            self._manifest["measurements"] = self._measurements
        scope = digest(self._manifest)
        rows = [Requirement(k, claim, s["role"], s["use"], "source owner", "independent custodian",
                            graph["name"], "supply signed original and clock record") for k, s in slots.items()]
        self._inventory = InputInventory(claim=claim, comparison=graph["comparison"], scope=scope,
                                         proposer=proposer, evaluator=evaluator, requirements=rows,
                                         assets=self._assets)
        self._availability = self._lineage()
        self._source_graph = graph
        self._nodes = {}
        self._by_name = {}
        total = 0
        for node in graph["nodes"]:
            links = [self._nodes[e["identity"]] for e in node["dependencies"]
                     if e["field"] not in node["contract_only"]]
            links.extend(self._availability[r["slot"]] for r in node["reads"])
            merged = Availability.combine(links)
            total += len(merged.slots) + len(merged.exclusions)
            require(total <= 200_000, "INVESTIGATION_LINEAGE_LIMIT")
            self._nodes[node["identity"]] = merged
            self._by_name[node["name"]] = node["identity"]

    def _lineage(self):
        from .dependency_order import canonical_waves

        edges = {k: set(t.parents) for k, t in self._timing.items()}
        require(all(names <= edges.keys() for names in edges.values()), "INVESTIGATION_UNDECLARED_PARENT")
        try:
            waves = canonical_waves(edges)
        except CycleError:
            raise VerificationError("INVESTIGATION_LINEAGE_CYCLE") from None
        aliases = {}
        for key, asset in self._assets.items():
            # A location, canonical JSON alias, group or ancestor is enough to
            # forbid relabelling private evidence as an issue-time feature.
            for pin in asset.lineage() | ({asset.location} if asset.location else set()):
                aliases.setdefault(pin, set()).add(self._slots[key]["use"])
        result, total = {}, 0
        for wave in waves:
            for key in wave:
                slot = self._slots[key]
                use = slot["use"]
                asset, timing = self._assets[key], self._timing[key]
                private = use in PRIVATE
                measurement = self._measurements.get(key) if slot["field"] == "asset" else None
                cutoff = self._assessment_cutoff if private else self._fit_cutoffs.get(key, self._cutoff)
                problems, latest = _timing(asset, timing, cutoff, self._archive, measurement)
                if key in self._fit_cutoffs and timing.receipt != "authenticated":
                    problems.add("unauthenticated_fit")
                if asset.status != ("sealed" if private else "released"):
                    problems.add("unreleased_original")
                if timing.operation == "original" and asset.ancestors:
                    problems.add("unbound_ancestry")
                if not (type(asset.group) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", asset.group)):
                    problems.add("missing_group")
                for pin in asset.lineage() | ({asset.location} if asset.location else set()):
                    other = aliases[pin]
                    if other & PRIVATE and len(other) > 1:
                        problems.add("private_alias")
                    if "develop" in other and use == "predict":
                        problems.add("development_alias")
                    if key in self._fit_cutoffs and "predict" in other:
                        problems.add("prediction_alias")
                parents = Availability.combine(result[p] for p in edges[key])
                if edges[key]:
                    # Physical custody reserves a single cutoff for the whole
                    # lineage. A later fit deadline must never extend a parent.
                    if any(self._fit_cutoffs.get(p) != self._fit_cutoffs.get(key) for p in parents.slots):
                        problems.add("retrospective_dependency")
                    known = set().union(*(self._assets[p].lineage() for p in parents.slots))
                    if not set(asset.ancestors) <= known:
                        problems.add("unbound_ancestry")
                    if any(self._slots[p]["use"] in PRIVATE for p in parents.slots) and not private:
                        problems.add("private_dependency")
                    if parents.latest is not None and latest is not None and parents.latest > latest:
                        problems.add("parent_after_derivation")
                stages = Availability.stages if use == "predict" else frozenset({use})
                own = Availability(frozenset({key}), frozenset({slot["role"]}), stages, latest,
                                   frozenset(key + "." + p for p in problems), timing.receipt == "archive_proxy")
                result[key] = Availability.combine((own, parents))
                total += len(result[key].slots) + len(result[key].exclusions)
                require(total <= 100_000, "INVESTIGATION_LINEAGE_LIMIT")
        return result

    @property
    def identity(self):
        return self._inventory.identity

    def manifest(self):
        """The host and signers inspect the complete metadata behind the scope digest."""
        return deepcopy(self._manifest)

    def statement(self, slot):
        """Body and digest for the two existing custody authorizations."""
        return self._inventory.statement(slot), self._inventory.selection(slot)

    def availability(self, member):
        require(member in self._by_name, "INVESTIGATION_MEMBER")
        return self._nodes[self._by_name[member]].report()

    def diagnose_availability(self, member):
        """Explain pre-issue exclusions from the host metadata without opening any assets."""
        from .diagnosis_source import exclusions
        require(member in self._by_name, "INVESTIGATION_MEMBER")
        return exclusions(self._source_graph, member, self._nodes[self._by_name[member]],
                          self._slots, self._availability, self._cutoff, self.identity)

    def seal(self, candidate, *, journal, clock, expected_head):
        from scicert.campaign.input_custody import CustodyJournal
        from scicert.core.codec import raw_digest

        require(type(journal) is CustodyJournal and type(candidate) is bytes and candidate, "CUSTODY_SEAL")
        return journal.seal_candidate(plan=self.identity, candidate=raw_digest(candidate),
                                      at=clock(), expected_head=expected_head)

    def release_statement(self, candidate, *, seal, stage, journal):
        from scicert.campaign.input_custody import CustodyJournal
        from scicert.core.codec import canonical, raw_digest

        require(type(journal) is CustodyJournal and stage in PRIVATE
                and type(candidate) is bytes and candidate, "CUSTODY_SEAL")
        pin = raw_digest(candidate)
        at = journal.sealed_at(seal=seal, plan=self.identity, candidate=pin)
        body = {"format": "scicert-assessment-release/1", "plan": self.identity,
                "graph": self._graph, "compilation": self._compilation, "candidate": pin,
                "stage": stage, "sealed_at": at, "seal": seal}
        return body, raw_digest(canonical(body))

    def prediction_reader(self, *, access, development=False):
        require(type(development) is bool, "INVESTIGATION_STAGE")
        return self._reader("develop" if development else "predict", access, None)

    def fit_reader(self, slots, *, access):
        """Preflight a single development selection without granting prediction access."""
        keys = frozenset(slots)
        require(0 < len(keys) <= 16 and keys <= self._fit_cutoffs.keys()
                and len({self._fit_cutoffs[k] for k in keys}) == 1, "INVESTIGATION_FIT_SCOPE")
        readings = {node["identity"]: node["fields"]["asset"] for node in self._source_graph["nodes"]
                    if node["operation"] == "source"}
        require(any(keys == {readings[item["reading"]] for item in node["inversion"]["observations"].values()}
                    for node in self._source_graph["nodes"] if node["operation"] == "infer" and "inversion" in node),
                "INVESTIGATION_FIT_SCOPE", "Select the complete measurement set of one inference")
        return self._reader("develop", access, None, fit_slots=keys)

    def _preflight_fit(self, keys, request):
        # Preflight permission on every selected original and prerequisite
        # before contacting the first locator. InputInventory.open rechecks
        # both signatures and the journal around every physical read.
        require(callable(request.get("read")), "CUSTODY_HOST")
        head, _, revoked = request["journal"].snapshot()
        require(head == request["expected_head"], "CUSTODY_STALE_HISTORY")
        now = request["clock"]()
        require(_time(now), "CUSTODY_CLOCK")
        protected = set()
        for key in sorted(keys):
            lineage = self._availability[key]
            require(not lineage.exclusions and lineage.stages == {"develop"},
                    "INVESTIGATION_EXCLUDED", ", ".join(sorted(lineage.exclusions)))
            require(lineage.latest is not None and lineage.latest <= now, "INVESTIGATION_DELIVERY_PENDING")
            protected.update(lineage.slots)
        require(protected <= self._fit_cutoffs.keys(), "INVESTIGATION_FIT_SCOPE")
        for key in sorted(protected):
            basis = self._inventory._authorize(
                key, trust=request["trust"], now=now, max_age=request["max_age"],
                cutoff=self._fit_cutoffs[key], signatures=request["signatures"],
                attachments=request["attachments"])
            require(basis.isdisjoint(revoked), "CUSTODY_REVOKED")

    def scoring_reader(self, candidate, *, stage, seal, authorization, access):
        """The evaluator retains this reader. The candidate never receives its handle."""
        body, subject = self.release_statement(candidate, seal=seal, stage=stage, journal=access["journal"])
        return self._reader(stage, access, (body, subject, authorization))

    def _release(self, release, request, now):
        from scicert.core.codec import canonical
        from scicert.evidence.attestations import verify_attestation

        body, subject, authorization = release
        trust = request["trust"]
        require(type(authorization) is dict and authorization.get("signer_id") == self._evaluator
                and _time(authorization.get("issued_at")) and authorization["issued_at"] >= body["sealed_at"],
                "INVESTIGATION_RELEASE")
        signed = verify_attestation(authorization, request["attachments"], trust.issuers,
                                    subject=subject, purpose="review", evaluation_time=now,
                                    max_age=request["max_age"], withdrawn=trust.withdrawn | trust.advisories)
        require(canonical(signed) == canonical(body), "INVESTIGATION_RELEASE")
        commitments = (body["candidate"], body["seal"], subject, authorization["payload"]["sha256"],
                       authorization["signature"]["sha256"])
        if body["format"] == "scicert-prospective-release/1":
            from .graph_prospective import verify_times
            require(body["completion"] == self.identity and body["plan"] != self.identity,
                    "PROSPECTIVE_SCOPE")
            verify_times(body, authorization, request["signatures"])
            commitments += (body["plan"], body["original_release"], self.identity)
            commitments += tuple(pin for row in body["arrivals"].values()
                                 for pin in (row["opportunity"], row["clock"], row["selection"]))
        else:
            require(body["plan"] == self.identity, "INVESTIGATION_RELEASE")
        return commitments

    def _reader(self, stage, access, release, *, fit_slots=frozenset()):
        from scicert.campaign.input_custody import CustodyJournal

        request = dict(access)
        request["exposed"] = tuple(request["exposed"])
        journal = request["journal"]
        require(type(journal) is CustodyJournal and callable(request.get("clock"))
                and "prerequisites" not in request and "commitments" not in request, "CUSTODY_HOST")
        cutoff = self._assessment_cutoff if stage in PRIVATE else self._cutoff
        require(request.get("cutoff", cutoff) == cutoff, "INVESTIGATION_CUTOFF")
        request["cutoff"] = cutoff
        if fit_slots:
            self._preflight_fit(fit_slots, request)

        def consume(key):
            require(key in self._slots, "INVESTIGATION_SLOT")
            slot, lineage = self._slots[key], self._availability[key]
            if fit_slots:
                require(key in fit_slots, "INVESTIGATION_FIT_SCOPE")
            else:
                require(lineage.slots.isdisjoint(self._fit_cutoffs), "INVESTIGATION_STAGE")
            require((slot["use"] in PRIVATE) == (stage in PRIVATE)
                    and stage in lineage.stages, "INVESTIGATION_STAGE")
            require(not lineage.exclusions, "INVESTIGATION_EXCLUDED",
                    ", ".join(sorted(lineage.exclusions)))
            # The issue cutoff can still be in the future. Check delivery on
            # the same clock samples used for reservation and after the read.
            def ready_clock():
                now = request["clock"]()
                require(_time(now), "CUSTODY_CLOCK")
                require(lineage.latest is not None and lineage.latest <= now, "INVESTIGATION_DELIVERY_PENDING")
                return now

            commitments = (self.identity,)
            if stage in PRIVATE:
                commitments = self._release(release, request, ready_clock())
                if "completion" in release[0]:
                    from .graph_prospective import verify_times
                    verify_times(release[0], release[2], request["signatures"], slots=lineage.slots)
            parents = tuple(sorted(lineage.slots - {key}))
            selected = {**request, "clock": ready_clock, "cutoff": self._fit_cutoffs.get(key, cutoff)}
            raw, custody = self._inventory.open(key, **selected, prerequisites=parents, commitments=commitments)
            request["expected_head"] = custody["access_head"]
            if stage in PRIVATE:
                if "completion" in release[0]:
                    verify_times(release[0], release[2], request["signatures"], slots=lineage.slots)
                require(self._release(release, request, custody["checked_at"]) == commitments,
                        "INVESTIGATION_RELEASE")
            sources = {}
            for k in sorted(lineage.slots):
                asset, t = self._assets[k], self._timing[k]
                sources[k] = {**t.body(), "version": asset.version, "original": asset.original,
                              "received_at": asset.received_at, "available_at": asset.available_at,
                              "acquired_at": asset.acquired_at, "cutoff": asset.cutoff,
                              "authenticated_receipt": t.receipt == "authenticated",
                              "authenticated_input_delivery": t.receipt == "authenticated" and t.delivered_at is not None}
                if k in self._measurements:
                    sources[k]["measurement"] = deepcopy(self._measurements[k])
            return raw, {"format": "scicert-investigation-read/1", "graph": self._graph, "stage": stage,
                         "slot": key, "roles": sorted(lineage.roles), "latest_required_at": lineage.latest,
                         "archive_proxy": lineage.proxy, "originals": sources, "custody": custody,
                         "assessment_release": release[1] if release else None, "forecast_delivered": False}

        return StageReader(consume)


class StageReader:
    """Same callable interface as the study readers. Only the host keeps receipts."""

    def __init__(self, consume):
        self._consume = consume
        self._receipts = []

    def __call__(self, slot, node=None):
        raw, receipt = self._consume(slot)
        self._receipts.append(receipt)
        return raw

    @property
    def receipts(self):
        return deepcopy(self._receipts)
