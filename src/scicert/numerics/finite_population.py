"""Exact combinatorics for uniformly sampling a finite population without replacement."""
from fractions import Fraction
from math import comb

from scicert.core.errors import require


def subset_from_rank(roster, n, rank):
    """Unrank a combination in the supplied population order."""
    require(type(n) is int and 0 <= n <= len(roster) and type(rank) is int and 0 <= rank < comb(len(roster),n),
            "FINITE_POPULATION_RANK")
    selected = []
    for i,member in enumerate(roster):
        if not n:
            break
        including = comb(len(roster)-i-1,n-1)
        if rank < including:
            selected.append(member)
            n -= 1
        else:
            rank -= including
    return selected


def hypergeometric_upper_tail(population, successes, sample, observed):
    """P(X >= observed) for a uniform sample of fixed size from this population."""
    require(all(type(x) is int for x in (population,successes,sample,observed)) and
            0 <= successes <= population and 0 <= sample <= population, "FINITE_POPULATION_COUNTS")
    terms = range(max(0, observed, sample-(population-successes)),min(successes,sample)+1)
    return Fraction(sum(comb(successes,k)*comb(population-successes,sample-k) for k in terms),
                    comb(population,sample))


def lower_success_count(population, sample, observed, alpha):
    """Smallest population count retained by the one-sided exact hypergeometric test."""
    require(all(type(x) is int for x in (population,sample,observed)) and 0 <= observed <= sample <= population
            and isinstance(alpha,Fraction) and 0 < alpha < 1, "FINITE_POPULATION_CONFIDENCE")
    low, high = observed, population-(sample-observed)
    while low < high:
        middle = (low+high)//2
        if hypergeometric_upper_tail(population,middle,sample,observed) <= alpha:
            low = middle+1
        else:
            high = middle
    return low
