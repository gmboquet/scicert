"""Reopen a signed-policy producer census without outcome or forecast values."""

from dataclasses import dataclass

from scicert.campaign.scientific_provenance import is_pin
from scicert.core.budget import Limits
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require

FORMAT = "scicert-dated-forecast-producer-roster/1"
_LIMITS = Limits(depth=8)


@dataclass(frozen=True)
class DatedProducers:
    identity: str
    entries: tuple


def open_producer_roster(raw, policy, binding_fields, opportunity):
    """Bind one exact producer bundle to every recorded UTC opportunity."""
    pin = policy["rule"].get("producer_roster_sha256")
    if pin is None:
        require(raw is None, "SCI_RSI_UNENROLLED_FORECAST_PRODUCER_ROSTER")
        return None
    require(is_pin(pin) and type(raw) is bytes and 0 < len(raw) <= _LIMITS.bytes
            and raw_digest(raw) == pin, "SCI_RSI_FORECAST_PRODUCER_ROSTER_ORIGINAL")
    roster = decode(raw, _LIMITS)
    require(type(roster) is dict and roster.keys() == {"format", "opportunities"}
            and roster["format"] == FORMAT and canonical(roster, _LIMITS) == raw,
            "SCI_RSI_FORECAST_PRODUCER_ROSTER_ORIGINAL")
    entries = roster["opportunities"]
    require(type(entries) is list and len(entries) == policy["label_count"],
            "SCI_RSI_FORECAST_PRODUCER_ROSTER_COUNT")
    expected_keys = {"ordinal", "origin_utc_s", "target_utc_s", *binding_fields}
    for ordinal, item in enumerate(entries):
        expected = opportunity(policy, ordinal)
        require(type(item) is dict and item.keys() == expected_keys
                and type(item["ordinal"]) is int and type(item["origin_utc_s"]) is int
                and type(item["target_utc_s"]) is list and all(type(value) is int for value in item["target_utc_s"])
                and all(item[key] == expected[key] for key in ("ordinal", "origin_utc_s", "target_utc_s"))
                and all(is_pin(item[key]) for key in binding_fields), "SCI_RSI_FORECAST_PRODUCER_ROSTER_ROW", str(ordinal))
    return DatedProducers(pin, tuple(entries))
