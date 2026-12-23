"""Content-addressed originals and disjoint scientific roles for a calibrated physical study."""
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics import proxy_calibration
from ..packages.evidence import original_bytes


class BoundedOriginals:
    """Authenticate immutable bytes once per pin and share one byte budget across a study."""

    def __init__(self, store, budget, *, diagnostic):
        self.diagnostic = diagnostic
        self.store = store
        self.budget = budget
        self.opened = {}
        self.documents = {}
        self.total = 0

    def original(self, pin):
        self.budget.tick()
        require(type(pin) is str, self.diagnostic + "_ORIGINAL")
        if pin not in self.opened:
            raw = original_bytes(self.store, pin, error_code=self.diagnostic + "_ORIGINAL", nonempty=True)
            require(len(raw) <= self.budget.limits.bytes - self.total, "BYTE_LIMIT", "Combined study originals")
            self.total += len(raw)
            self.opened[pin] = raw
        return self.opened[pin]

    def document(self, pin):
        raw = self.original(pin)
        if pin not in self.documents:
            self.documents[pin] = decode(raw, self.budget.limits)
        return self.documents[pin]


class Originals(BoundedOriginals):
    """Also prevent reassignment of calibrated physical original roles by byte alias."""

    def __init__(self, store, request, budget, *, diagnostic="HISTORY_WINDOW"):
        super().__init__(store, budget, diagnostic=diagnostic)
        self.aliases = {}
        self.roles = {raw_digest(request): "request",
                      raw_digest(canonical(decode(request, budget.limits), budget.limits)): "request"}

    def adopt(self, pin, role):
        doc = self.document(pin)
        if pin not in self.aliases:
            self.aliases[pin] = raw_digest(canonical(doc, self.budget.limits))
        for identity in (pin, self.aliases[pin]):
            require(self.roles.setdefault(identity, role) == role, self.diagnostic + "_ORIGINAL_ROLE_ALIAS")
        return doc


def read_physical(value, originals, budget, *, censored_channels=(), planned_channels=()):
    from . import calibrated_proxy_history as calibrated

    wrapper = originals.adopt(value["model_digest"], "wrapper")
    planned_channels = tuple(planned_channels)
    ref, kind, observations, bounds, readings, curves = calibrated.read_study(
        wrapper, value["target_id"], originals.document, budget, censored_channels=censored_channels, planned_channels=planned_channels)
    planned = {ref["channels"][k]["source"] for k in planned_channels}
    readings = readings - planned
    rosters = (("physical-model", {wrapper["physical_model"]}), ("reading", readings), ("planned-instrument", planned),
               ("calibration", set(wrapper["calibrations"].values())),
               ("dynamics", {s["dynamics"] for s in ref["worlds"].values()}))
    for role, pins in rosters:
        for pin in sorted(pins):
            originals.adopt(pin, role)
    return wrapper, ref, kind, observations, bounds, readings, curves


def calibration_chains(pins, document, budget):
    """Identify the ordered original stage records after read_curve has admitted their calibrations."""
    chains = {}
    total_bytes = 0
    for pin in sorted(set(pins)):
        doc = document(pin)
        require(type(doc) is dict and doc.get("format") in proxy_calibration.FORMATS, "PROXY_CALIBRATION_SCHEMA")
        if doc["format"] != proxy_calibration.CHAIN_FORMAT:
            continue
        stages = doc.get("stages")
        require(type(stages) is list and len(stages) > 0, "PROXY_CALIBRATION_STAGES")
        require(len(stages) <= proxy_calibration.MAX_STAGES, "RESOURCE_LIMIT", "Proxy calibration stages")
        ordered = []
        for stage in stages:
            require(type(stage) is dict and stage.keys() == {"output_unit", "knots"}, "PROXY_CALIBRATION_SCHEMA")
            knots = stage["knots"]
            require(type(knots) is list and len(knots) >= 2, "PROXY_CALIBRATION_KNOTS")
            require(len(knots) <= proxy_calibration.MAX_KNOTS, "RESOURCE_LIMIT", "Proxy calibration knots")
            budget.tick(1 + len(knots))
            require(type(stage["output_unit"]) is dict and stage["output_unit"].keys() == {"type", "scale", "offset"}
                    and all(type(pair) is list and len(pair) == 2 for pair in knots), "PROXY_CALIBRATION_SCHEMA")
            encoded = canonical(stage, budget.limits)
            total_bytes += len(encoded)
            require(total_bytes <= budget.limits.bytes, "BYTE_LIMIT", "Combined original calibration stages")
            ordered.append(raw_digest(encoded))
        chains[pin] = ordered
    if chains:
        canonical(chains, budget.limits)
    return chains


def report_calibration_chains(finding, curve_docs, budget):
    documents = dict(curve_docs.values())
    chains = calibration_chains(documents, documents.__getitem__, budget)
    if chains:
        finding["calibration_chains"] = chains


def inherit_calibration_chains(finding, child, calibrations):
    """Propagate an admitted child's stage inventory for this exact channel-to-curve roster."""
    require(child["calibrations"] == calibrations, "CALIBRATED_HISTORY_CHANNEL_ROSTER")
    if "calibration_chains" in child:
        chains = child["calibration_chains"]
        require(type(chains) is dict and chains and chains.keys() <= set(calibrations.values()),
                "CALIBRATED_HISTORY_CHAIN_ROSTER")
        finding["calibration_chains"] = chains
