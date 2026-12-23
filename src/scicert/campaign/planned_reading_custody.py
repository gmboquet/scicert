"""Recognize measurement content and public metadata in original collection files."""
import re

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..evidence import finite_world_measurements as model, measurement_context as context
from ..evidence.planned_reading_release import ACQUISITION
from ..packages.evidence import original_bytes


_PIN = re.compile(rb"sha256:[a-f0-9]{64}")
_DATED = (context.DATED_CHANNEL_FORMAT, context.INTERVAL_CHANNEL_FORMAT)
OBSERVATIONS = (model.OBSERVATION, context.CHANNEL_FORMAT, context.TIMED_CHANNEL_FORMAT, *_DATED, ACQUISITION,
                "scicert-joint-dated-control/1", "scicert-prospective-stratigraphic-reading/1",
                "scicert-prospective-stratigraphic-reading/2", "scicert-native-whole-trap-inventory/1")


def _document(raw):
    try:
        return decode(raw)
    except VerificationError as error:
        if error.status == "RESOURCE_LIMIT":
            raise
        return None


def _pins(raw):
    return {pin.decode("ascii") for pin in _PIN.findall(raw)}


def embedded_observations(document, formats=OBSERVATIONS):
    """Canonical identities of represented observations, independent of their container."""
    result, pending = set(), [document]
    while pending:
        node = pending.pop()
        if isinstance(node, dict):
            if node.get("format") in formats:
                result.add(raw_digest(canonical(node)))
            pending.extend(node.values())
        elif isinstance(node, list):
            pending.extend(node)
    return result


def referenced_pins(raw, *, embedded_formats=(context.DATED_CHANNEL_FORMAT,)):
    doc = _document(raw)
    if doc is None:
        return _pins(raw)
    return _pins(canonical(doc)) | embedded_observations(doc, embedded_formats)


def released_identities(pin, raw):
    """An opaque delivery supplies its byte identity; JSON also supplies recognized originals."""
    doc = _document(raw)
    if doc is None:
        # Strict JSON null also has a canonical identity.
        if raw.strip() == b"null":
            return {pin, raw_digest(b"null")}
        return {pin}
    return {pin, raw_digest(canonical(doc))} | embedded_observations(doc)


def _matches_observation(node, selected_sample, designs, design_pins):
    if "value" not in node and "reported_interval" not in node:
        return False
    instrument = node.get("instrument")
    if type(instrument) is str and instrument in design_pins:
        return True
    if selected_sample and node.get("format") in OBSERVATIONS:
        return True
    channel = node.get("channel")
    if node.get("format") not in _DATED or type(channel) is not str or channel not in designs:
        return False
    design = designs[channel]
    if any(node.get(k) != design[k] for k in ("quantity", "support", "time_unit", "time_datum")):
        return False
    # Two dated readings of the same signal can refer to disjoint epochs.
    low, high = model._interval(node.get("age"))
    start, end = model._interval(design["age"])
    return low <= end and start <= high


def collection_reader(rows, originals, *, public_pins=(), measurement_pins=()):
    """Bind original metadata once for all collections in an issue."""
    designs, design_pins, public_models = {}, set(), set()
    for name, row in rows.items():
        pin = row["instrument"]
        data = original_bytes(originals, pin, error_code="PLANNED_READING_VALIDATION_INSTRUMENT", nonempty=True)
        design = decode(data)
        require(type(design) is dict and design.get("format") == context.PLANNED_CHANNEL_FORMAT
                and design.get("channel") == name, "PLANNED_READING_VALIDATION_INSTRUMENT")
        designs[name] = design
        design_pins.update((pin, raw_digest(canonical(design))))
    for pin in public_pins:
        data = original_bytes(originals, pin, error_code="PLANNED_READING_VALIDATION_ORIGINAL", nonempty=True)
        public_models.update((pin, raw_digest(canonical(decode(data)))))
    public = {k: {d[k] for d in designs.values()} for k in ("quantity", "support", "time_datum")}
    for k in ("instrument", "instrument_source", "design"):
        public[k] = design_pins
    for k in ("calibration", "calibration_digest", "dynamics", "simulation", "simulation_digest", "model"):
        public[k] = public_models
    public["origin"] = {d["unit"]["type"]["origin"] for d in designs.values() if "origin" in d["unit"]["type"]}
    private = set()
    for pin in measurement_pins:
        data = original_bytes(originals, pin, error_code="PLANNED_READING_VALIDATION_ORIGINAL", nonempty=True)
        private.update(released_identities(pin, data))

    def references(raw):
        return _collection_references(raw, rows, designs, design_pins, public, private)

    return references


def _collection_references(raw, rows, designs, design_pins, public, private):
    """Metadata exceptions are field-specific. Opaque originals expose only literal pins."""
    document = _document(raw)
    if document is None:
        return _pins(raw)
    pins, pending = set(), [(document, False)]
    while pending:
        node, selected_sample = pending.pop()
        if isinstance(node, dict):
            if "sample" in node or "family" in node:
                selected_sample = any(node.get("family") == row["family"] or
                                      (node.get("sample") == row["sample"] and
                                       node.get("collection", row["collection"]) == row["collection"])
                                      for row in rows.values())
            require(not _matches_observation(node, selected_sample, designs, design_pins)
                    and not (selected_sample and node.get("format") == ACQUISITION),
                    "PLANNED_READING_VALIDATION_COLLECTION_OBSERVATION")
            if node.get("format") in OBSERVATIONS:
                pins.add(raw_digest(canonical(node)))
            for key, value in node.items():
                pins.update(_pins(key.encode("ascii")))
                if type(value) is str and value in public.get(key, ()) and value not in private:
                    continue
                # A chart may carry additional identifiers besides the affine point origin.
                if key == "unit" and any(value == design["unit"] for design in designs.values()):
                    pins.update(_pins(canonical(value)) & private)
                    continue
                pending.append((value, selected_sample))
        elif isinstance(node, list):
            pending.extend((value, selected_sample) for value in node)
        elif isinstance(node, str):
            pins.update(_pins(node.encode("ascii")))
    return pins
