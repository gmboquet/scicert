"""Host-approved byte inventory for the selected Lean toolchain and libraries.

The approval digest is trusted host configuration, never a producer instruction.
This measures selected Lean files, not the Python/OS TCB or binary/source equality.
"""
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import re
import stat
from .codec import decode
from .errors import VerificationError

FORMAT = 'geolean-proof-environment/0.2'
# SciCert used the same inventory schema before GeoLean became standalone.
# The host must still supply a pin for the original, unmodified manifest bytes.
READABLE_FORMATS = frozenset({FORMAT, 'scicert-proof-environment/0.2'})
MAX_MANIFEST = 64 * 1024 * 1024
HASH = re.compile(r'sha256:[0-9a-f]{64}')


class EnvironmentIntegrityError(VerificationError, ValueError):
    """A stable verifier diagnostic, also usable by administrative callers."""


def fail(message, code='ENVIRONMENT_INTEGRITY'):
    raise EnvironmentIntegrityError(code, message)


def canonical(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True, allow_nan=False) + '\n').encode('ascii')


def digest(data):
    return 'sha256:' + hashlib.sha256(data).hexdigest()


def file_hash(path, *, tick=None):
    hasher = hashlib.sha256()
    with path.open('rb') as stream:
        while block := stream.read(1024 * 1024):
            if tick is not None:
                tick()
            hasher.update(block)
    return 'sha256:' + hasher.hexdigest()


def safe_path(text):
    if type(text) is not str or not text or '\\' in text or not text.isascii() or any(ord(c) < 32 for c in text):
        fail('Unsafe manifest path', 'ENVIRONMENT_MANIFEST_INVALID')
    path = PurePosixPath(text)
    if not path.parts or path.is_absolute() or str(path) != text or any(p in ('.', '..') for p in path.parts) or len(path.parts) > 64:
        fail('Unsafe manifest path', 'ENVIRONMENT_MANIFEST_INVALID')
    return path


def _metadata(manifest):
    if (type(manifest) is not dict
        or set(manifest) != {'format', 'platform', 'compiler', 'trust', 'inventory'}
        or type(manifest['format']) is not str
        or manifest['format'] not in READABLE_FORMATS):
        fail('Wrong proof environment manifest', 'ENVIRONMENT_MANIFEST_INVALID')
    actual_platform = manifest['platform']
    if type(actual_platform) is not dict or set(actual_platform) != {'system', 'machine'} or not all(type(v) is str for v in actual_platform.values()):
        fail('Invalid environment platform', 'ENVIRONMENT_MANIFEST_INVALID')
    compiler = manifest['compiler']
    if type(compiler) is not dict or set(compiler) != {'version', 'relative_path'} or type(compiler['version']) is not str or compiler['relative_path'] != 'toolchain/bin/lean':
        fail('Invalid environment compiler binding', 'ENVIRONMENT_MANIFEST_INVALID')
    trust = manifest['trust']
    if type(trust) is not dict or set(trust) != {'mode', 'source_rebuild_established', 'publisher_authentication_established', 'limits'}:
        fail('Invalid environment trust declaration', 'ENVIRONMENT_MANIFEST_INVALID')
    if trust['mode'] != 'measured-binary-TCB' or trust['source_rebuild_established'] is not False or trust['publisher_authentication_established'] is not False:
        fail('Unsupported environment trust mode', 'UNSUPPORTED_ENVIRONMENT_TRUST_MODE')
    if type(trust['limits']) is not list or not all(type(v) is str for v in trust['limits']):
        fail('Invalid environment trust limits', 'ENVIRONMENT_MANIFEST_INVALID')
    entries = manifest['inventory']
    if type(entries) is not dict or not 1 <= len(entries) <= 100_000:
        fail('Invalid manifest inventory', 'ENVIRONMENT_MANIFEST_INVALID')
    for key, entry in entries.items():
        safe_path(key)
        if key.split('/')[0] not in ('toolchain', 'project') or type(entry) is not dict:
            fail('Unknown environment component', 'ENVIRONMENT_MANIFEST_INVALID')
        kind = entry.get('type')
        if kind == 'file':
            if set(entry) != {'type', 'sha256', 'bytes', 'executable'} or type(entry['bytes']) is not int or not 0 <= entry['bytes'] < 2**63 or type(entry['executable']) is not bool or type(entry['sha256']) is not str or not HASH.fullmatch(entry['sha256']):
                fail('Invalid manifest file record', 'ENVIRONMENT_MANIFEST_INVALID')
        elif kind == 'directory':
            if set(entry) != {'type'}:
                fail('Invalid manifest directory record', 'ENVIRONMENT_MANIFEST_INVALID')
        elif kind == 'symlink':
            target = entry.get('target')
            if set(entry) != {'type', 'target'} or type(target) is not str or not target or not target.isascii() or '\\' in target or any(ord(c) < 32 for c in target) or PurePosixPath(target).is_absolute():
                fail('Invalid manifest symlink record', 'ENVIRONMENT_MANIFEST_INVALID')
        else:
            fail('Invalid manifest file type', 'ENVIRONMENT_MANIFEST_INVALID')
    for key in ['toolchain', 'project', 'toolchain/bin', 'project/.lake', 'project/.lake/packages']:
        if entries.get(key) != {'type': 'directory'}:
            fail('Missing environment layout: ' + key, 'ENVIRONMENT_MANIFEST_INVALID')
    if entries.get('toolchain/bin/lean', {}).get('type') != 'file' or entries['toolchain/bin/lean']['executable'] is not True:
        fail('Missing executable compiler record', 'ENVIRONMENT_MANIFEST_INVALID')


def inventory(root, *, expected=None, tick=None):
    """Stream a complete inventory; reject undeclared/oversized files before reads."""
    root = Path(root).resolve()
    result = {}
    stack = [root]
    try:
        while stack:
            directory = stack.pop()
            with os.scandir(directory) as iterator:
                for item in iterator:
                    if tick is not None:
                        tick()
                    path = Path(item.path)
                    key = path.relative_to(root).as_posix()
                    safe_path(key)
                    if len(result) >= (len(expected) if expected is not None else 100_000):
                        fail('Environment integrity mismatch: additional entries')
                    if expected is not None and key not in expected:
                        fail('Environment integrity mismatch: undeclared ' + key)
                    mode = path.lstat().st_mode
                    if stat.S_ISLNK(mode):
                        target = os.readlink(path)
                        if Path(target).is_absolute() or not path.resolve().is_relative_to(root):
                            fail('Escaping environment symlink: ' + key)
                        if not path.exists():
                            fail('Dangling environment symlink: ' + key)
                        record = {'type': 'symlink', 'target': target}
                    elif stat.S_ISREG(mode):
                        if mode & (stat.S_ISUID | stat.S_ISGID):
                            fail('Privileged file mode: ' + key)
                        size = path.stat().st_size
                        if expected is not None and (expected[key]['type'] != 'file' or expected[key]['bytes'] != size):
                            fail('Environment integrity mismatch: file size/type ' + key)
                        record = {'type': 'file', 'sha256': file_hash(path, tick=tick),
                                  'bytes': size, 'executable': bool(mode & 0o111)}
                    elif stat.S_ISDIR(mode):
                        record = {'type': 'directory'}
                        stack.append(path)
                    else:
                        fail('Unsupported environment file type: ' + key)
                    if expected is not None and record != expected[key]:
                        fail('Environment integrity mismatch: ' + key)
                    result[key] = record
    except (OSError, RuntimeError) as error:
        fail('Cannot inventory proof environment: ' + type(error).__name__)
    return result


def verify_tree(root, manifest, *, check_platform=True, tick=None):
    _metadata(manifest)
    if check_platform and manifest['platform'] != {'system': platform.system(), 'machine': platform.machine()}:
        fail('Environment platform mismatch', 'UNSUPPORTED_ENVIRONMENT_PLATFORM')
    actual = inventory(root, expected=manifest['inventory'], tick=tick)
    if actual != manifest['inventory']:
        fail('Environment integrity mismatch: missing entries')
    return {'passed': True, 'entries': len(actual),
            'file_bytes': sum(v.get('bytes', 0) for v in actual.values()),
            'manifest_sha256': digest(canonical(manifest))}


def load_manifest(path, expected):
    if type(expected) is not str or not HASH.fullmatch(expected):
        fail('Invalid expected manifest digest', 'ENVIRONMENT_MANIFEST_INVALID')
    path = Path(path)
    try:
        if path.is_symlink() or not path.is_file() or path.stat().st_size > MAX_MANIFEST:
            fail('Invalid or oversized environment manifest', 'ENVIRONMENT_MANIFEST_INVALID')
        with path.open('rb') as stream:
            data = stream.read(MAX_MANIFEST + 1)
    except OSError as error:
        fail('Cannot read environment manifest: ' + type(error).__name__, 'ENVIRONMENT_MANIFEST_INVALID')
    if len(data) > MAX_MANIFEST or digest(data) != expected:
        fail('Manifest digest mismatch', 'ENVIRONMENT_MANIFEST_DIGEST')
    manifest = decode(data)
    if data != canonical(manifest):
        fail('Noncanonical manifest', 'ENVIRONMENT_MANIFEST_INVALID')
    _metadata(manifest)
    return manifest


@dataclass(frozen=True, init=False, slots=True)
class ProofEnvironment:
    root: Path
    identity: str
    _bytes: bytes

    def __init__(self, root, manifest, expected):
        data = load_manifest(Path(manifest), expected)
        object.__setattr__(self, 'root', Path(root).resolve())
        object.__setattr__(self, 'identity', expected)
        object.__setattr__(self, '_bytes', canonical(data))

    @property
    def manifest(self):
        # Return no alias to the committed approval bytes.
        return json.loads(self._bytes)

    trust_prefix = 'GeoLean.proof-environment/'

    @property
    def trust_token(self):
        return self.trust_prefix + self.identity

    def verify(self, *, tick=None):
        return verify_tree(self.root, self.manifest, tick=tick)

    def require_selection(self, compiler, dependencies):
        if Path(compiler).resolve() != (self.root / 'toolchain/bin/lean').resolve() or Path(dependencies).resolve() != (self.root / 'project/.lake/packages').resolve():
            fail('Compiler/dependency selection escaped the approved environment', 'ENVIRONMENT_SELECTION_MISMATCH')

    def require_declared_lock(self, lock):
        entry = self.manifest['inventory'].get('project/.lake/packages/mathlib/lake-manifest.json', {})
        if entry.get('type') != 'file' or entry.get('sha256') != lock['sha256'] or entry.get('bytes') != lock['bytes']:
            fail('Wire dependency lock differs from selected environment', 'ENVIRONMENT_DEPENDENCY_LOCK')

    def require_import_inventory(self, imports, compiled):
        """Bind measured imports to the selected environment and fresh owned objects."""
        inventory = self.manifest['inventory']
        roots = {'dependencies': 'project/.lake/packages', 'toolchain': 'toolchain'}
        owned = {entry['module']: entry['object_sha256'] for entry in compiled}
        observed = set()
        for entry in imports:
            module, component = entry['module'], entry['component']
            path = safe_path(entry['path'])
            if component == 'owned':
                expected_path = PurePosixPath(*module.split('.')).with_suffix('.olean')
                if (module in observed or module not in owned or path != expected_path
                        or owned[module] != entry['sha256']):
                    fail('Owned import differs from fresh compiler output: ' + module,
                         'ENVIRONMENT_OWNED_IMPORT_MISMATCH')
                observed.add(module)
                continue
            root = roots.get(component)
            approved = inventory.get(f'{root}/{path}', {}) if root else {}
            if (path.suffix != '.olean' or approved.get('type') != 'file'
                    or approved.get('sha256') != entry['sha256'] or approved.get('bytes') != entry['bytes']):
                fail('Imported object differs from selected environment: ' + module,
                     'ENVIRONMENT_IMPORTED_OBJECT_MISMATCH')
        if observed != owned.keys():
            fail('Missing freshly compiled owned imports', 'ENVIRONMENT_OWNED_IMPORT_MISMATCH')

    def receipt(self):
        data = self.manifest
        return {'manifest_sha256': self.identity, 'platform': data['platform'],
                'trust_mode': 'measured-binary-TCB', 'inventory_entries': len(data['inventory']),
                'file_bytes': sum(v.get('bytes', 0) for v in data['inventory'].values()),
                'validation': 'complete inventory before and after verification session',
                'imported_binaries_in_tcb': True, 'source_rebuild_established': False,
                'publisher_authentication_established': False,
                'external_tcb': ['Python runtime and dependencies', 'host OS, loader and hardware'],
                'filesystem_assumption': 'trusted administrator; no hostile concurrent filesystem mutation'}
