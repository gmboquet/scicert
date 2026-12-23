"""Host-approved proof environment inventory with SciCert wire identities."""

import os

from .._vendor.geolean.proof_environment import (
    FORMAT as GEOLEAN_FORMAT,
    HASH as HASH,
    MAX_MANIFEST as MAX_MANIFEST,
    EnvironmentIntegrityError as EnvironmentIntegrityError,
    ProofEnvironment as _GeoLeanProofEnvironment,
    VerificationError as VerificationError,
    _metadata as _metadata,
    canonical as canonical,
    digest as digest,
    fail as fail,
    file_hash as file_hash,
    inventory as _inventory,
    load_manifest as _load_manifest,
    safe_path as safe_path,
    verify_tree as _verify_tree,
)

FORMAT = 'scicert-proof-environment/0.2'


def _selected(path, *, manifest=False):
    from .lean_imports import selected_path, selected_root

    code = "ENVIRONMENT_MANIFEST_INVALID" if manifest else "ENVIRONMENT_INTEGRITY"
    try:
        return selected_path(path, code=code) if manifest else selected_root(path, code=code)
    except (VerificationError, OSError) as error:
        fail("Cannot select proof environment path: " + str(error), code)


def load_manifest(path, expected):
    return _load_manifest(_selected(path, manifest=True), expected)


def _same_root(selection, path):
    if _selected(path) != selection:
        fail("The selected proof environment directory changed")


def inventory(root, *, expected=None, tick=None):
    selected = _selected(root)
    result = _inventory(selected[0], expected=expected, tick=tick)
    _same_root(selected, root)
    return result


def verify_tree(root, manifest, *, check_platform=True, tick=None):
    selected = _selected(root)
    result = _verify_tree(selected[0], manifest, check_platform=check_platform, tick=tick)
    _same_root(selected, root)
    return result


class ProofEnvironment(_GeoLeanProofEnvironment):
    """Retain the selected directory as well as the independently pinned inventory."""

    __slots__ = ('_selected_root',)
    trust_prefix = 'SciCert.proof-environment/'

    def __init__(self, root, manifest, expected):
        selected = _selected(root)
        super().__init__(selected[0], _selected(manifest, manifest=True), expected)
        object.__setattr__(self, '_selected_root', selected)
        packages = "project/.lake/packages/"
        for key in self.manifest["inventory"]:
            if key.startswith(packages) and os.pathsep in key[len(packages):].split("/", 1)[0]:
                fail("Ambiguous Lean package search path", "ENVIRONMENT_MANIFEST_INVALID")
        _same_root(selected, self.root)

    def verify(self, *, tick=None):
        _same_root(self._selected_root, self.root)
        result = super().verify(tick=tick)
        _same_root(self._selected_root, self.root)
        return result

    def require_selection(self, compiler, dependencies):
        _same_root(self._selected_root, self.root)
        # Check the declared targets themselves. Comparing two resolved
        # names alone can accept the same redirected toolchain path twice.
        from .lean_imports import selected_path

        code = "ENVIRONMENT_SELECTION_MISMATCH"
        try:
            expected_compiler = selected_path(self.root / "toolchain/bin/lean", code=code)
            expected_dependencies = selected_path(self.root / "project/.lake/packages", code=code, directory=True)
            if (selected_path(compiler, code=code) != expected_compiler
                    or selected_path(dependencies, code=code, directory=True) != expected_dependencies):
                fail("Compiler or dependency path outside the selected environment", code)
        except EnvironmentIntegrityError:
            raise
        except VerificationError as error:
            fail(str(error), code)
