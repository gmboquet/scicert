"""Executable checks for the reservoir and revision examples in the README."""
from fractions import Fraction as Q
from math import exp
from pathlib import Path

import pytest

from scicert.language.v1 import api
from scicert.language.v1.ast import LanguageError
from scicert.language.v1.studies import check_study, predict_study, replay_study, summary

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
BASIN = EXAMPLES / "balances"


@pytest.mark.parametrize("rate,window,finding", [
    ("2", (225, Q(465, 2)), "SUPPORTED"),
    ("3", (Q(345, 2), 180), "REFUTED"),
    ("2.1", (Q(435, 2), 225), "INCONCLUSIVE"),
])
def test_first_passage_and_replay(rate, window, finding):
    source = (BASIN / "routing.sci").read_bytes().replace(b"inflow: 2 [", f"inflow: {rate} [".encode())
    forecast = predict_study(source)
    assert tuple(map(Q, forecast["first_passage"]["interval_s"])) == window

    def analytic_volume(seconds):
        z = float(seconds) / 240
        return 4 * float(rate) * (1 - (1 + z) * exp(-z))

    assert analytic_volume(window[0]) < 2 < analytic_volume(window[1])
    data = {"arrival": (BASIN / "arrival.csv").read_bytes()}
    review = check_study(source, data=data, forecast=forecast)
    assert summary(review)["claims"] == {"accuracy": "SUPPORTED", "arrival_time": finding}
    assert replay_study(source, review, data=data, forecast=forecast) == review
    with pytest.raises(LanguageError) as caught:
        check_study(source, data=data, forecast={**forecast, "status": "CHANGED"})
    assert caught.value.code == "STUDY_FORECAST_MISMATCH"


@pytest.mark.parametrize("binding,outcome", [("trial", "OPEN"), ("instrument_trial", "CONTRAST")])
def test_a_contrast_alone_never_selects_a_model(binding, outcome):
    folder = EXAMPLES / "flood"
    source = (folder / "revisions.sci").read_bytes()
    options = {"dependencies": ((folder / "flow_library.sci").read_bytes(),), "binding": binding}
    pair = api.cycle(source, **options)
    assert pair["status"] == outcome
    assert pair["adopted"] is None and pair["authority"]["improvement"] is False
    assert {arm["decision"] for arm in pair["arms"].values()} == {True}
    assert api.cycle(source, **options, receipt=pair) == pair
