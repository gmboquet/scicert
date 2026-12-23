"""Physical coordinates and categorical metadata carried by an original observation."""
from ..core.budget import Budget, Limits
from ..core.errors import require
from ..core.measures import unit
from ..numerics.rational import rational

CHANNEL_FORMAT = "scicert-bounded-channel-observation/2"
TIMED_CHANNEL_FORMAT = "scicert-bounded-channel-observation/3"
DATED_CHANNEL_FORMAT = "scicert-bounded-channel-observation/4"
INTERVAL_CHANNEL_FORMAT = "scicert-interval-channel-observation/1"
PLANNED_CHANNEL_FORMAT = "scicert-planned-channel-instrument/1"
HISTORICAL_FORMAT = "scicert-independent-observed-constraint/2"


def label(value):
    return type(value) is str and 0 < len(value) <= 160 and value == value.strip()


def chart(value):
    return unit(value, Budget(Limits(input_integer_bits=256)))


def interval(value):
    require(type(value) is dict and set(value) == {"value", "absolute_error", "unit"}, "MEASUREMENT_CONTEXT_READING")
    ty, scale, offset = chart(value["unit"])
    center, error = rational(value["value"], 256), rational(value["absolute_error"], 256)
    require(error >= 0, "MEASUREMENT_CONTEXT_READING")
    return ty, (center - error) * scale + offset, (center + error) * scale + offset


def validate(values):
    require(type(values) is dict and 0 < len(values) <= 32 and all(label(k) for k in values), "MEASUREMENT_CONTEXT")
    for value in values.values():
        if type(value) is str:
            require(label(value), "MEASUREMENT_CONTEXT")
        else:
            interval(value)
