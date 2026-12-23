"""Exact order tests for a binary sequence conditional on its category counts."""
from fractions import Fraction
from math import comb


def _compositions(total, parts):
    """Count ordered partitions into strictly positive parts."""
    if parts == 0:
        return int(total == 0)
    return comb(total - 1, parts - 1) if parts <= total else 0


def _runs_counts(zeros, ones):
    counts = {}
    for runs in range(1, zeros + ones + 1):
        first, second = (runs + 1) // 2, runs // 2
        # Two starting symbols, each with positive run lengths.
        count = (_compositions(zeros, first) * _compositions(ones, second)
                 + _compositions(ones, first) * _compositions(zeros, second))
        if count:
            counts[runs] = count
    return counts


def _split_counts(size, ones, first_size):
    second_size = size - first_size
    return {
        first_ones: comb(first_size, first_ones) * comb(second_size, ones - first_ones)
        for first_ones in range(max(0, ones - second_size), min(ones, first_size) + 1)
    }


def _two_tails(counts, observed, total):
    lower = sum(count for value, count in counts.items() if value <= observed)
    upper = sum(count for value, count in counts.items() if value >= observed)
    # At the smallest or largest attainable statistic, one tail is extremal.
    smallest_tail = min(counts[min(counts)], counts[max(counts)])
    return min(Fraction(1), Fraction(2 * min(lower, upper), total)), min(
        Fraction(1), Fraction(2 * smallest_tail, total),
    )


def binary_order_tests(bits):
    """Return exact two-sided p-values and the attainable minima for a nonempty sequence."""
    size = len(bits)
    ones = sum(bits)
    total = comb(size, ones)
    runs = 1 + sum(left != right for left, right in zip(bits, bits[1:]))
    first_size = size // 2
    first_ones = sum(bits[:first_size])
    runs_p, runs_min = _two_tails(_runs_counts(size - ones, ones), runs, total)
    split_p, split_min = _two_tails(_split_counts(size, ones, first_size), first_ones, total)
    return (
        ("runs", runs, runs_p, runs_min),
        ("first_half_hits", first_ones, split_p, split_min),
    )
