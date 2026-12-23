"""General installation. There are no implicit graph profile providers."""
from .errors import VerificationError


FAMILIES = ()


def authorize(graph_sha256, checker_sha256):
    raise VerificationError("NATIVE_GRAPH_UNAVAILABLE")
