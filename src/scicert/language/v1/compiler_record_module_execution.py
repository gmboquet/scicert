"""Public original-file concrete record module certification and fresh replay."""
from hashlib import sha256

from . import compiler_record_modules as bridge

native = bridge.native
PROFILE = 'canonical-locked-concrete-record-modules/1'
LAYOUT_PROFILE = 'original-layout-locked-concrete-record-modules/1'


def requested(compiled):
    """Select the broader semantics when the standalone sequential route cannot."""
    if not bridge.records.requested(compiled):
        return False
    if any(r['kind'] not in {'record','input','function','let'} for r in compiled['typed_ir']):
        return False
    if any(m['imports'] for m in compiled['lock']['modules']):
        return True
    phase = 0
    for row in compiled['typed_ir']:
        current = {'record': 0, 'input': 1, 'function': 2, 'let': 3}.get(row['kind'], 4)
        if current < phase:
            return True
        phase = current
    return bridge.modules.gl.requested(compiled)


def prepare(source, dependencies, module_lock, compiled, limits, inputs=None, original_request=None):
    if not compiled['inputs'] and (inputs or original_request is not None):
        raise native._native_error('NATIVE_INPUT_UNUSED', 'The original module graph declares no inputs')
    e = bridge.prepare(source, dependencies, module_lock, inputs, limits, original_request,
                       compilation=compiled)
    e.pop('public_execution_admitted')
    packet = e['input_request_bytes'].encode('ascii')
    originals = {row['id']['source_sha256']: row['source_utf8'].encode('ascii') for row in e['original_files']}
    layout = any(bridge.file_bytes(file) != originals[file['id']['source_sha256']]
                 for file in e['source']['files'])
    e.update(format=native.EVIDENCE_FORMAT, profile=LAYOUT_PROFILE if layout else PROFILE,
             source_sha256=compiled['source_sha256'], module_lock_sha256=native.digest(compiled['lock']),
             typed_ir_sha256=native.digest(compiled['typed_ir']),
             execution_plan_sha256=native.digest(compiled['execution_plan']),
             compilation_identity=compiled['identity'],
             source_map='original-source-sha256-and-utf8-byte-spans/1',
             input_request_sha256=native.digest(e['inputs']),
             input_request_bytes_sha256='sha256:' + sha256(packet).hexdigest())
    return e


def render(e, source=None, original_inputs=None, original_request=None, *,
           dependencies=None, module_lock=None):
    # Rendering a diagnostic may reconstruct saved originals. Authoritative
    # prove/replay always uses `prove` with independent caller attachments.
    if source is None:
        source = next(f['source_utf8'].encode('ascii') for f in e['original_files']
                      if f['id'] == e['source']['root'])
    if dependencies is None:
        dependencies = tuple(f['source_utf8'].encode('ascii') for f in e['original_files']
                             if f['id'] != e['source']['root'])
        module_lock = native.canonical(e['adopted_lock']) if dependencies else None
    if original_inputs is None and original_request is None:
        original_request = e['input_request_bytes'].encode('ascii')
    return bridge.render(e, source, dependencies=dependencies, module_lock=module_lock,
                         original_inputs=original_inputs, original_request=original_request)


def prove(source, e, installation, proof_path, budget, *, dependencies=(), module_lock=None,
          original_inputs=None, original_request=None):
    return bridge.prove(source, e, installation, proof_path, budget, dependencies=dependencies,
                        module_lock=module_lock, original_inputs=original_inputs,
                        original_request=original_request)
