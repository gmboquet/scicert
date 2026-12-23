from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass, asdict
from time import monotonic
from .errors import require


_elapsed_deadline_enabled = ContextVar('elapsed_deadline_enabled', default=True)


def elapsed_deadlines_enabled():
    """Return the wall-clock policy selected by the current host scope."""
    return _elapsed_deadline_enabled.get()


@contextmanager
def without_elapsed_deadline():
    """Disable automatic wall-clock deadlines within a host validation scope."""
    token = _elapsed_deadline_enabled.set(False)
    try:
        yield
    finally:
        _elapsed_deadline_enabled.reset(token)

@dataclass(frozen=True)
class Limits:
    bytes: int = 64*1024*1024
    depth: int = 128
    nodes: int = 2_000_000
    string_chars: int = 8192
    objects: int = 100000
    graph_depth: int = 4096
    input_integer_bits: int = 4096
    arithmetic_bits: int = 262144
    steps: int = 10_000_000
    seconds: int = 60
    def __post_init__(self):
        require(all(type(x) is int and x>0 for x in asdict(self).values()),'LIMITS_INVALID')
    def to_dict(self):return asdict(self)

class Budget:
    def __init__(self,limits=None):
        self.limits=limits or Limits();self.started=monotonic();self.steps=0;self.arithmetic_peak_bits=0
        self._elapsed_deadline_enabled = elapsed_deadlines_enabled()
    def remaining_seconds(self):
        if self._elapsed_deadline_enabled and elapsed_deadlines_enabled():
            return self.limits.seconds - (monotonic() - self.started)
        return None
    def tick(self,n=1):
        self.steps+=n
        require(self.steps<=self.limits.steps,'RESOURCE_LIMIT','Verification step budget exceeded')
        remaining = self.remaining_seconds()
        require(remaining is None or remaining >= 0,'TIME_LIMIT','Verification wall time exceeded')
    def fraction(self,q):
        self.tick();width=max(abs(q.numerator).bit_length(),q.denominator.bit_length())
        self.arithmetic_peak_bits=max(self.arithmetic_peak_bits,width)
        require(width<=self.limits.arithmetic_bits,'ARITHMETIC_LIMIT')
        return q
