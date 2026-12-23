"""Authenticate empirical calibration for the originals named by a W38 chart return."""

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from .attestations import require_independent_reviewer
from .geolean_handoff_common import LIMITS, authenticate, fields, original_reader, verify_source_index
from .workload_measurement import _digest


PREFIX = "release/w38-chart-field-calibration/"
SELECTION_PATH = PREFIX + "selection.json"
_FORMAT = "scicert-w38-chart-field-calibration"
SELECTION = _FORMAT + "-selection/1"
HANDOFF = _FORMAT + "-handoff/1"
RESULT = _FORMAT + "-reviewed/1"
_CODE = "W38_CHART_FIELD_CALIBRATION"
_ROOTS = ("handoff_sha256", "origin_attestation_sha256", "review_attestation_sha256")
_MATERIAL = ("reference_field", "physical_field", "calibration_method", "calibration_observations")
_FORMAL_PINS = ("trust_snapshot", "publication_sha256", "chart_selection_sha256", "reference_selection_sha256")


def calibration_scope(formal):
    """Name the original cases and the particular native return adopting their geometry."""
    return {
        "formal_return_sha256": formal["selection_sha256"],
        "candidate": formal["scope"]["candidate"],
        **{name: formal["scope"][name] for name in _FORMAL_PINS},
        "cases": formal["case_bindings"],
    }


def calibration_statement(handoff_pin, *, origin_pin=None):
    if origin_pin is None:
        return {"format": _FORMAT + "-origin/1", "handoff_sha256": handoff_pin}
    return {
        "format": _FORMAT + "-review/1", "handoff_sha256": handoff_pin,
        "origin_attestation_sha256": origin_pin,
        "determination": "CALIBRATION_APPROVED_FOR_SELECTED_FIELD_REALIZATIONS",
    }


def review_chart_calibration(artifacts, *, adopted_digest, formal, trust, now, max_age):
    """Reopen signed calibration originals against an authenticated rectangular return."""
    scope = calibration_scope(formal)
    raw = artifacts.get(SELECTION_PATH)
    require(_digest(adopted_digest) and type(raw) is bytes and 0 < len(raw) <= LIMITS.bytes
            and raw_digest(raw) == adopted_digest, _CODE + "_SELECTION_PIN")
    selection = fields(decode(raw, LIMITS), ("format", "formal_return_sha256", *_ROOTS), _CODE + "_SELECTION")
    require(raw == canonical(selection, LIMITS) and selection["format"] == SELECTION
            and selection["formal_return_sha256"] == scope["formal_return_sha256"]
            and scope["trust_snapshot"] == trust.identity(), _CODE + "_SELECTION")
    blocked = trust.withdrawn | trust.advisories
    upstream = {scope[name] for name in ("formal_return_sha256", *_FORMAL_PINS)}
    roots = (adopted_digest, *(selection[name] for name in _ROOTS))
    require(all(map(_digest, roots)) and len(set(roots)) == len(roots)
            and (blocked | upstream).isdisjoint(roots), _CODE + "_ROOTS")
    consumed = {SELECTION_PATH}

    def take(pin):
        path = PREFIX + "objects/" + pin.removeprefix("sha256:")
        value = artifacts[path]
        consumed.add(path)
        return value

    read = original_reader(take, blocked, prefix=_CODE)
    handoff_pin, origin_pin, review_pin = (selection[name] for name in _ROOTS)
    handoff_raw = read(handoff_pin, LIMITS.bytes)
    handoff = fields(decode(handoff_raw, LIMITS),
                     ("format", "scope", "origin_issuer", "review_issuer", "material"), _CODE + "_HANDOFF")
    require(handoff["format"] == HANDOFF and canonical(handoff, LIMITS) == handoff_raw
            and handoff["scope"] == scope, _CODE + "_SCOPE")
    author, reviewer = handoff["origin_issuer"], handoff["review_issuer"]
    issuers = trust.issuers
    require(all(type(name) is str and name in issuers for name in (author, reviewer)), _CODE + "_ISSUERS")
    require_independent_reviewer(issuers, reviewer, author)
    material = fields(handoff["material"], scope["cases"], _CODE + "_MATERIAL")
    budget = Budget(LIMITS)
    material_pins = {
        verify_source_index(reference, read, budget, prefix=_CODE)
        for case in material.values()
        for reference in fields(case, _MATERIAL, _CODE + "_MATERIAL").values()
    }
    require((upstream | set(roots)).isdisjoint(material_pins), _CODE + "_ALIAS")
    auth = dict(subject=handoff_pin, trust=trust, now=now, max_age=max_age, read=read,
                occupied=upstream | set(roots) | material_pins, prefix=_CODE)
    originated, origin = authenticate(origin_pin, calibration_statement(handoff_pin),
                                       signer=author, purpose="origin", **auth)
    reviewed, review = authenticate(review_pin, calibration_statement(handoff_pin, origin_pin=origin_pin),
                                    signer=reviewer, purpose="review", **auth)
    require(originated <= reviewed <= now, _CODE + "_CHRONOLOGY")
    require({path for path in artifacts if path.startswith(PREFIX)} == consumed, _CODE + "_CLOSURE")
    return {
        "format": RESULT, "scope": scope, "selection_sha256": adopted_digest, "handoff_sha256": handoff_pin,
        "material": material,
        "origin": {"issuer": author, "attested_at": originated, **origin},
        "review": {"issuer": reviewer, "attested_at": reviewed, **review},
    }, tuple(sorted(consumed))
