"""Bind continuous physical probes to dated horizons on a shared model clock.

The field convention places 1950 CE at zero and assigns exactly 31,557,600
model seconds to each year. Increasing BP ages map to decreasing model times.
"""
from scicert.core.codec import digest
from scicert.core.errors import require
from scicert.evidence import joint_chronology as chronology
from scicert.numerics.rational import format_q


MODEL_SECONDS_PER_YEAR = 31_557_600
TIME_DATUM = digest({
    "format": "scicert-stratigraphic-clock/1",
    "origin": "1950-CE",
    "direction": "positive-toward-future",
    "unit": "s",
    "model_seconds_per_year": format_q(MODEL_SECONDS_PER_YEAR),
})


def _bind_probe(probe, event, chronology_pin, sections, events, axes, deposition):
    require(type(event) is str and event in events, "STRATIGRAPHIC_EVENT")
    require(type(probe) is dict and probe.get("time_datum") == TIME_DATUM, "STRATIGRAPHIC_CLOCK")
    location = events[event]
    # The original dated-horizon location uses a canonical rational depth.
    original = {**location, "depth": format_q(location["depth"])}
    support = digest({"chronology": chronology_pin, "location": original})
    require(probe.get("support") == support, "STRATIGRAPHIC_HORIZON_SUPPORT")

    intercept, slope = chronology._age(location, sections)
    age = probe.get("age")
    require(type(age) is dict and age.keys() == {"constant", "coefficients"}
            and age["constant"] == format_q(-MODEL_SECONDS_PER_YEAR * intercept),
            "STRATIGRAPHIC_PROBE_AGE")
    terms = age["coefficients"]
    require(type(terms) is dict and terms.keys() <= axes.keys()
            and terms.get(deposition, "0/1") == format_q(-MODEL_SECONDS_PER_YEAR * slope)
            and all(v == "0/1" for name, v in terms.items() if name != deposition),
            "STRATIGRAPHIC_PROBE_AGE")


def bind_probes(ref, chronology_pin, sections, events, parameter_order, target_event, channel_events):
    """Check the target and each original reading against one parsed archive history.

    `sections`, `events` and `parameter_order` come from the opened chronology.
    A channel may sample the same horizon as another channel or as the target.
    """
    require(type(ref) is dict, "STRATIGRAPHIC_STUDY")
    axes = ref.get("nuisance_bounds")
    require(type(axes) is dict and isinstance(parameter_order, (tuple, list))
            and len(parameter_order) == 2 and all(type(name) is str and name in axes for name in parameter_order)
            and parameter_order[0] != parameter_order[1], "STRATIGRAPHIC_SHARED_PARAMETERS")
    probes = ref.get("probes")
    channels = ref.get("channels")
    require(type(probes) is dict and probes.keys() == {"target", "channels"}
            and type(probes["channels"]) is dict and type(channels) is dict and type(channel_events) is dict
            and channels.keys() == probes["channels"].keys() == channel_events.keys(), "STRATIGRAPHIC_PROBE_COVERAGE")
    deposition = parameter_order[1]
    _bind_probe(probes["target"], target_event, chronology_pin, sections, events, axes, deposition)
    for name, event in channel_events.items():
        _bind_probe(probes["channels"][name], event, chronology_pin, sections, events, axes, deposition)
