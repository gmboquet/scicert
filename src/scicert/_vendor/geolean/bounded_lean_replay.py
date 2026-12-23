"""Bounded, content-addressed Lean compilation replay for long research audits.

A cache entry is reusable only for the same absolute source, source bytes,
compiler identity and externally approved environment manifest. Every cache hit
copies and rehashes the retained object. This is a local execution aid, not
independent evidence or a substitute for the Lean kernel.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

FORMAT = 'geolean-bounded-lean-replay/0.1'


def sha(raw):
    return 'sha256:' + hashlib.sha256(raw).hexdigest()


class BoundedLeanReplay:
    record_format = FORMAT

    def __init__(self, installation, cache_root, environment_digest):
        self.installation = installation
        self.cache_root = cache_root.absolute() if cache_root else None
        self.environment_digest = environment_digest
        self.hits = 0
        self.misses = 0
        if self.cache_root is not None:
            if self.cache_root.is_symlink():
                raise ValueError('Replay cache root cannot be a symlink')
            (self.cache_root / 'objects').mkdir(parents=True, exist_ok=True)
            (self.cache_root / 'records').mkdir(parents=True, exist_ok=True)

    def _paths(self, source):
        key = hashlib.sha256(str(source.resolve()).encode()).hexdigest()
        return (self.cache_root / 'objects' / (key + '.olean'),
                self.cache_root / 'records' / (key + '.json'))

    def _hit(self, source, output, source_digest):
        object_path, record_path = self._paths(source)
        if not record_path.is_file() or record_path.is_symlink():
            return None
        try:
            saved = json.loads(record_path.read_text())
            expected = {
                'format': self.record_format,
                'source': str(source.resolve()),
                'source_sha256': source_digest,
                'compiler': self.installation.version,
                'compiler_sha256': sha(self.installation.compiler.read_bytes()),
                'environment_manifest_sha256': self.environment_digest,
            }
            if any(saved.get(key) != value for key, value in expected.items()):
                return None
            if saved['record']['outcome'] != 'ACCEPTED':
                return None
            if object_path.is_symlink() or sha(object_path.read_bytes()) != saved['object_sha256']:
                return None
            output.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(object_path, output)
            if sha(output.read_bytes()) != saved['object_sha256']:
                raise ValueError('Replay object copy failed integrity verification')
        except (OSError, ValueError, KeyError, TypeError, json.JSONDecodeError):
            return None
        self.hits += 1
        return dict(saved['record'], replay_cache_hit=True)

    def compile(self, folder, name, timeout):
        source = folder / (name + '.lean')
        output = self.installation.library_cache / (name + '.olean')
        output.parent.mkdir(parents=True, exist_ok=True)
        source_digest = sha(source.read_bytes())
        if self.cache_root is not None:
            cached = self._hit(source, output, source_digest)
            if cached is not None:
                return cached
        self.misses += 1
        start = time.monotonic()
        try:
            run = subprocess.run(
                [str(self.installation.compiler), '-j', '1', '-o', str(output), str(source)],
                cwd=folder, env=self.installation.environment(), text=True,
                capture_output=True, timeout=timeout)
            diagnostic = run.stdout + run.stderr
            found = re.findall(r'depends on axioms: \[(.*?)\]', diagnostic, re.S)
            axioms = sorted({a.strip() for group in found for a in group.split(',') if a.strip()})
            outcome = ('PROCESS_FAILURE' if run.returncode < 0 else
                       'COMPILATION_REJECTED' if run.returncode else
                       'AXIOM_POLICY' if not set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'} else
                       'ACCEPTED')
            record = {'module': name, 'outcome': outcome, 'exit_code': run.returncode,
                      'axioms': axioms, 'diagnostics': diagnostic}
        except subprocess.TimeoutExpired:
            record = {'module': name, 'outcome': 'TIME_LIMIT'}
        record.update(elapsed_seconds=round(time.monotonic() - start, 3),
                      source_sha256=source_digest, replay_cache_hit=False)
        if self.cache_root is not None and record['outcome'] == 'ACCEPTED':
            object_path, record_path = self._paths(source)
            object_temporary = object_path.with_suffix('.tmp')
            record_temporary = record_path.with_suffix('.tmp')
            shutil.copyfile(output, object_temporary)
            os.replace(object_temporary, object_path)
            saved = {
                'format': self.record_format,
                'source': str(source.resolve()),
                'source_sha256': source_digest,
                'object_sha256': sha(object_path.read_bytes()),
                'compiler': self.installation.version,
                'compiler_sha256': sha(self.installation.compiler.read_bytes()),
                'environment_manifest_sha256': self.environment_digest,
                'record': record,
            }
            record_temporary.write_text(json.dumps(saved, indent=2) + '\n')
            os.replace(record_temporary, record_path)
        return record

    def receipt(self):
        return {
            'format': self.record_format,
            'enabled': self.cache_root is not None,
            'cache_hits': self.hits,
            'fresh_compilations': self.misses,
            'source_and_environment_bound': True,
            'object_integrity_checked_on_every_hit': True,
            'independent_evidence': False,
        }
