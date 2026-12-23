"""Tests of the coupled example and its refusal boundaries."""
from fractions import Fraction as Q

import pytest

from examples.diffusion.validation import assess, dependence_check, diffusion, downstream, packet
from scicert.core.errors import VerificationError
from scicert.numerics.equilibrated_flux_certificates import verify_equilibrated_flux


def test_verified_discretization_is_not_automatically_accurate_enough():
    coarse, fine, forcing = diffusion()
    assert (coarse.qoi.lower, coarse.qoi.upper) == (Q(-31, 120), Q(41, 120))
    assert coarse.energy_error_squared == Q(5, 36)
    assert fine.energy_error_squared == Q(1, 16)
    assert fine.qoi.lower <= forcing[0] <= forcing[1] <= fine.qoi.upper
    readings = [Q(1, 20), Q(1, 10)] * 64
    with pytest.raises(ValueError, match="allowance"):
        assess(downstream((fine.qoi.lower, fine.qoi.upper)), readings)
    predicted = downstream(forcing)
    assert assess(predicted, readings)[0] == "SUPPORTED"
    assert assess(predicted, [x + Q(3, 20) for x in readings])[0] == "INCONCLUSIVE"
    assert assess(predicted, [x + Q(2, 5) for x in readings])[0] == "REFUTED"
    with pytest.raises(ValueError, match="128"):
        assess(predicted, readings[:-1])


def test_bad_flux_and_too_small_error_witness_are_rejected():
    bad = packet()
    bad["flux"][0]["scale"] = "0/1"
    with pytest.raises(VerificationError, match="FLUX_EQUILIBRIUM"):
        verify_equilibrated_flux(bad)
    bad = packet()
    bad["energy_error_bound"] = "1/4"
    with pytest.raises(VerificationError, match="CONTINUUM_ERROR_WITNESS"):
        verify_equilibrated_flux(bad)


def test_dependence_breaks_the_nominal_coverage():
    _, _, forcing = diffusion()
    independent, copied = dependence_check(downstream(forcing))
    assert 0 < independent <= Q(1, 20)
    assert copied == 1
