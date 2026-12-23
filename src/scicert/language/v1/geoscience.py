"""Compatibility interface for scientific constructors from before package namespaces."""
from types import MappingProxyType

from scicert.packages import CATALOG


CONSTRUCTORS = MappingProxyType({name: fields for name, fields in CATALOG.constructors.items() if "." not in name})
INFERENCE = frozenset(CONSTRUCTORS) & CATALOG.inference
VALIDATION = frozenset(CONSTRUCTORS) & CATALOG.validation
check_arguments = CATALOG.check_arguments
verify = CATALOG.verify
