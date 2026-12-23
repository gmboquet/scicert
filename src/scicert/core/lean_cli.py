"""Command-line selection of a host-approved Lean installation."""
from pathlib import Path

from .errors import require
from .lean_bridge import LeanInstallation


def add_lean_options(parser, *, prefix='', default_timeout=60):
    parser.add_argument('--' + prefix + 'lean', type=Path)
    parser.add_argument('--' + prefix + 'lean-dependencies', type=Path)
    parser.add_argument('--' + prefix + 'proof-store', type=Path)
    parser.add_argument('--' + prefix + 'lean-timeout', type=int, default=default_timeout,
                        help='Maximum seconds for each Lean command')
    parser.add_argument('--' + prefix + 'proof-environment-root', type=Path)
    parser.add_argument('--' + prefix + 'proof-environment-manifest', type=Path)
    parser.add_argument('--' + prefix + 'proof-environment-digest', help='Manifest digest selected independently by the host')
    parser.add_argument('--' + prefix + 'owned-library', type=Path, help='Host-selected compiled Lean library')
    parser.add_argument('--' + prefix + 'owned-library-digest', help='Host-approved digest of the compiled library manifest')


def selected_lean(args, *, prefix='', measure_compiler=False):
    def option(name):
        return getattr(args, prefix.replace('-', '_') + name, None)

    if option('lean') is None:
        require(option('owned_library') is None and option('owned_library_digest') is None,
                'OWNED_LIBRARY_APPROVAL', 'Owned imports require an approved Lean backend')
        return None
    require(option('lean_dependencies') is not None, 'LEAN_DEPENDENCIES_REQUIRED',
            'Pass the independently pinned dependency directory')
    return LeanInstallation(
        option('lean'), option('lean_dependencies'), environment_root=option('proof_environment_root'),
        environment_manifest=option('proof_environment_manifest'), expected_environment=option('proof_environment_digest'),
        artifact_directory=option('proof_store'), timeout=option('lean_timeout'),
        owned_library=option('owned_library'), owned_library_digest=option('owned_library_digest'),
        measure_compiler=measure_compiler,
    )
