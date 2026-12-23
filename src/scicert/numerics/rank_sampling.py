"""Uniform bounded rank selection from whole big-endian OS byte words, with replay."""
import re
from secrets import token_bytes

from ..core.errors import require

RULE = "uniform-bytes-first-accepted-rank/v1"


def _parameters(choices):
    require(type(choices) is int and choices > 0, "RANK_DRAW_SPACE")
    width = ((choices - 1).bit_length() + 7) // 8
    capacity = 1 << (8 * width)
    return width, capacity - capacity % choices


def draw(choices):
    """Retain each rejected word and the first accepted word; a singleton needs no entropy."""
    width, cutoff = _parameters(choices)
    words = []
    if width:
        while True:
            raw = token_bytes(width)
            require(type(raw) is bytes and len(raw) == width, "RANK_DRAW_SOURCE")
            words.append(raw.hex())
            candidate = int.from_bytes(raw, "big")
            if candidate < cutoff:
                return candidate % choices, {"rule": RULE, "words": words}
    return 0, {"rule": RULE, "words": words}


def replay(choices, trace):
    width, cutoff = _parameters(choices)
    require(type(trace) is dict and trace.keys() == {"rule", "words"} and trace["rule"] == RULE and
            type(trace["words"]) is list, "RANK_DRAW_ENTROPY")
    words = trace["words"]
    if width == 0:
        require(not words, "RANK_DRAW_ENTROPY")
        return 0
    require(words, "RANK_DRAW_ENTROPY")
    for i, word in enumerate(words):
        require(type(word) is str and len(word) == 2 * width and re.fullmatch("[0-9a-f]+", word), "RANK_DRAW_WORD")
        value = int(word, 16)
        require((value < cutoff) == (i == len(words) - 1), "RANK_DRAW_FIRST_ACCEPTANCE")
    return value % choices
