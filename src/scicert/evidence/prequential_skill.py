"""Time-uniform evidence from prespecified bets on a chronological series of paired block wins."""
from fractions import Fraction

from ..core.errors import require
from ..numerics.rational import format_q, rational

RULE = "predictable-mixture-of-block-win-bets/v1"


def validate(rule, cases, case_blocks):
    code = "PROMOTION_SEQUENTIAL_SKILL_RULE"
    require(type(rule) is dict and set(rule) == {"rule","block_order","bets"} and rule["rule"] == RULE, code)
    order = [case_blocks[case] for case in cases]
    # Every block is completed before the next block can contribute a sign.
    runs = [block for i,block in enumerate(order) if i == 0 or block != order[i-1]]
    require(rule["block_order"] == runs and len(runs) == len(set(runs)), code)
    bets = rule["bets"]
    require(type(bets) is list and 1 <= len(bets) <= 16, code)
    fractions, total = set(), Fraction()
    for bet in bets:
        require(type(bet) is dict and set(bet) == {"fraction","weight"}, code)
        fraction, weight = (rational(bet[k], 128) for k in ("fraction","weight"))
        require(0 < fraction <= 1 and 0 < weight <= 1 and fraction not in fractions, code)
        fractions.add(fraction)
        total += weight
    require(total == 1, code)


def evaluate(rule, block_means, margin, alpha):
    """Ville's upper bound conditional on Pr(win | past blocks) <= 1/2.

    For a bet fraction f in [0,1], multiplying by (1+f) for a win
    and (1-f) otherwise has conditional expectation at most one.
    A fixed convex mixture of these nonnegative wealth processes starts at one.
    """
    bets = [(rational(b["fraction"]),rational(b["weight"])) for b in rule["bets"]]
    wealth = [Fraction(1)] * len(bets)
    peak = Fraction(1)
    first_crossing = None
    history = []
    for block in rule["block_order"]:
        won = block_means[block] > margin
        mixture = Fraction()
        for i,(fraction,weight) in enumerate(bets):
            wealth[i] *= 1 + fraction if won else 1 - fraction
            require(max(abs(wealth[i].numerator).bit_length(),wealth[i].denominator.bit_length()) <= 4096,
                    "PROMOTION_ARITHMETIC_LIMIT")
            mixture += weight * wealth[i]
            require(max(abs(mixture.numerator).bit_length(),mixture.denominator.bit_length()) <= 4096,
                    "PROMOTION_ARITHMETIC_LIMIT")
        peak = max(peak,mixture)
        if first_crossing is None and mixture*alpha >= 1:
            first_crossing = block
        history.append({"block":block,"win":won,"mixture_e_value":format_q(mixture)})
    return {"rule":RULE,"bets":rule["bets"],"blocks":history,"maximum_e_value":format_q(peak),
            "anytime_p_value_upper":format_q(1/peak),"first_crossing_block":first_crossing,
            "at_or_below_alpha":first_crossing is not None,
            "sampling_premise":"conditional block win probability at most one half in the preregistered order",
            "external_observation_order_established":False}
