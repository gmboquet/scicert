"""Exact conservative host witness for a bounded integer reservoir cascade.

For each storage S_j and outflow Q_j=S_j/k, the explicit update is
S_j(new) = (1-dt/k) S_j(old) + dt Q_(j-1)(old). All terms are rational.
Nonnegative inflow and 0 <= dt/k <= 1 preserve nonnegative storage.
This is a host computational witness, not a formal proof or field validation.
"""

from fractions import Fraction

from ..core.errors import require

MAX_RESERVOIRS = 16
MAX_BLOCKS = 256
MAX_STEPS = 4096
MAX_INPUT_BITS = 256


def cascade_exact_witness(block_volumes: tuple[Fraction, ...], reservoirs: int,
                          storage_hours: Fraction, interval_hours: Fraction,
                          substeps: int, output_intervals: int) -> dict:
    """Return exact mass and nonnegativity evidence for piecewise uniform input.

    Volumes are in a single declared volume unit. Time parameters share an
    hour unit. Outflow is integrated over each output interval. The caller
    must separately establish the source/units of all supplied inputs.
    """
    require(type(block_volumes) is tuple and 0 < len(block_volumes) <= MAX_BLOCKS and
            all(type(v) is Fraction and v >= 0 and
                v.numerator.bit_length() <= MAX_INPUT_BITS and
                v.denominator.bit_length() <= MAX_INPUT_BITS
                for v in block_volumes), 'EARTH_RESERVOIR_INPUT')
    require(type(reservoirs) is int and 1 <= reservoirs <= MAX_RESERVOIRS and
            type(storage_hours) is Fraction and storage_hours > 0 and
            type(interval_hours) is Fraction and interval_hours > 0 and
            storage_hours.numerator.bit_length() <= MAX_INPUT_BITS and
            storage_hours.denominator.bit_length() <= MAX_INPUT_BITS and
            interval_hours.numerator.bit_length() <= MAX_INPUT_BITS and
            interval_hours.denominator.bit_length() <= MAX_INPUT_BITS and
            type(substeps) is int and substeps >= 1 and
            type(output_intervals) is int and len(block_volumes) <= output_intervals and
            output_intervals * substeps <= MAX_STEPS, 'EARTH_RESERVOIR_SCOPE')
    dt = interval_hours / substeps
    ratio = dt / storage_hours
    require(ratio <= 1, 'EARTH_RESERVOIR_EXPLICIT_STABILITY')
    storage = [Fraction(0) for _ in range(reservoirs)]
    outputs = []
    input_total = Fraction(0)
    output_total = Fraction(0)
    minimum_storage = Fraction(0)
    for interval in range(output_intervals):
        rate = block_volumes[interval] / interval_hours if interval < len(block_volumes) else Fraction(0)
        interval_out = Fraction(0)
        for _ in range(substeps):
            old_out = [s / storage_hours for s in storage]
            for j in range(reservoirs):
                inflow = rate if j == 0 else old_out[j-1]
                storage[j] = (1-ratio) * storage[j] + dt * inflow
                minimum_storage = min(minimum_storage, storage[j])
            interval_out += dt * old_out[-1]
            input_total += dt * rate
        outputs.append(interval_out)
        output_total += interval_out
    final_storage = sum(storage, Fraction(0))
    residual = input_total - output_total - final_storage
    require(residual == 0 and minimum_storage >= 0, 'EARTH_RESERVOIR_INVARIANT')
    return {'interval_outflow_volumes': tuple(outputs),
            'input_volume': input_total, 'output_volume': output_total,
            'final_storage_volume': final_storage,
            'minimum_storage_volume': minimum_storage,
            'mass_balance_residual': residual,
            'substep_hours': dt, 'stability_ratio': ratio,
            'steps': output_intervals * substeps}
