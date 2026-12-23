"""Publish a paired solver readout from independently selected originals."""

from time import time
from types import MappingProxyType

from ..core.errors import require
from ..core.identity import build_identity, registry_identity
from . import _language_readout as common


SOLVER_APPROVAL = "scicert-foreign-solver-language-readout-approval/1"
SOLVER_PUBLICATION = "scicert-foreign-solver-language-readout-publication/1"
SOLVER_MANIFEST = "foreign-solver-language-readout.json"
SOLVER_SELECTION = "scicert-language-foreign-solver-readout-selection/1"
_CODE = "FOREIGN_SOLVER_LANGUAGE_READOUT"


def _load():
    from . import language_solver_readout as provider

    require(provider.SELECTION == SOLVER_SELECTION, _CODE + "_APPROVAL")
    return provider, provider.prepare_solver_readout


_SCHEME = common.ReadoutScheme(
    SOLVER_APPROVAL, SOLVER_PUBLICATION, SOLVER_MANIFEST, "scicert-foreign-solver",
    _CODE, "readout_support_sha256", MappingProxyType({SOLVER_SELECTION: "pair_sha256"}), _load,
)


def __getattr__(name):
    if name == "solver_readout":
        return _load()[0]
    raise AttributeError(name)


def prepare_from_files(path, pin, *, output, solver=True):
    """Accept only an explicit paired solver publication on this route."""
    require(solver is True, _CODE + "_APPROVAL")
    return common.publish(path, pin, output=output, scheme=_SCHEME, clock=time,
                          build_identity=build_identity, registry_identity=registry_identity)


def solver_main(argv=None):
    return common.run_cli(argv, prepare_from_files)


if __name__ == "__main__":
    raise SystemExit(solver_main())
