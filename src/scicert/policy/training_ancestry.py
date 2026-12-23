"""Durable record, release and checkpoint dependencies in the training store.

The host owns the database and supplies withdrawals and training manifests. A
lineage declaration records which inputs a trainer used. It does not attest to
training quality or prove that a trainer disclosed every input.
"""
from contextlib import contextmanager
import hashlib
import os
import re

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..evidence.attestations import attachment_bytes, verify_attestation
from .trust_snapshot import TrustSnapshot


NON_PROMOTION = "scicert-training-non-promotion/1"
GRAPH_SCHEMA = """
    CREATE TABLE IF NOT EXISTS training_artifacts (
        kind TEXT NOT NULL, identity TEXT NOT NULL, manifest BLOB NOT NULL,
        PRIMARY KEY(kind, identity)
    );
    CREATE TABLE IF NOT EXISTS training_dependencies (
        kind TEXT NOT NULL, identity TEXT NOT NULL, parent_kind TEXT NOT NULL, parent TEXT NOT NULL,
        PRIMARY KEY(kind, identity, parent_kind, parent),
        FOREIGN KEY(kind, identity) REFERENCES training_artifacts(kind, identity)
    );
    CREATE INDEX IF NOT EXISTS training_descendants ON training_dependencies(parent_kind,parent);
    CREATE TABLE IF NOT EXISTS training_admitted_records (
        identity TEXT PRIMARY KEY, record BLOB NOT NULL, admission BLOB NOT NULL
    );
    CREATE TABLE IF NOT EXISTS training_admission_history (
        identity TEXT NOT NULL REFERENCES training_admitted_records(identity),
        digest TEXT NOT NULL, admission BLOB NOT NULL, PRIMARY KEY(identity,digest)
    );
    CREATE TABLE IF NOT EXISTS training_withdrawals (
        kind TEXT NOT NULL, identity TEXT NOT NULL, reason TEXT NOT NULL,
        PRIMARY KEY(kind, identity, reason)
    );
    CREATE TABLE IF NOT EXISTS training_non_promotion (
        identity TEXT PRIMARY KEY, checkpoint TEXT NOT NULL,
        request BLOB NOT NULL, attestation BLOB NOT NULL, signature BLOB NOT NULL
    );
"""


def _non_promotion_request(raw, attestation, attachments, *, identity, reviewer, trust, now, max_age):
    require(type(raw) is bytes, 'TRAINING_NON_PROMOTION_ORIGINAL')
    request = decode(raw)
    require(raw_digest(raw) == identity and type(request) is dict and set(request) == {
        'format', 'checkpoint', 'reviewer', 'decision', 'reason', 'withdrawals',
    } and request['format'] == NON_PROMOTION and request['decision'] == 'RETAIN_QUARANTINE' and
            type(request['checkpoint']) is str and re.fullmatch(r'sha256:[0-9a-f]{64}', request['checkpoint']) and
            type(request['reason']) is str and bool(request['reason'].strip()) and
            type(request['withdrawals']) is list and bool(request['withdrawals']),
            'TRAINING_NON_PROMOTION_ORIGINAL')
    require(type(reviewer) is str and request['reviewer'] == reviewer and type(attestation) is dict and
            attestation.get('signer_id') == reviewer, 'TRAINING_NON_PROMOTION_REVIEWER')
    issuers = trust.issuers
    require(reviewer in issuers and (max_age is None or
            issuers[reviewer]['valid_from'] <= now <= issuers[reviewer]['valid_until']),
            'TRAINING_NON_PROMOTION_REVIEWER')
    body = verify_attestation(
        attestation, attachments, issuers, subject=identity, purpose='review',
        evaluation_time=now, max_age=max_age, withdrawn=trust.withdrawn | trust.advisories,
    )
    require(attestation['payload']['sha256'] == identity and attachments.get(identity) == raw and body == request,
            'TRAINING_NON_PROMOTION_ORIGINAL')
    return request


def _non_promotion_receipt(identity, request, attestation, state):
    return {
        'format': 'scicert-training-non-promotion-receipt/1', 'identity': identity,
        'checkpoint': request['checkpoint'], 'reviewer': request['reviewer'],
        'attestation_sha256': raw_digest(canonical(attestation)),
        'decision': request['decision'], 'withdrawals': request['withdrawals'], 'reason': request['reason'],
        'checkpoint_quarantined': not state['usable'],
        'covers_current_withdrawals': request['withdrawals'] == state['withdrawals'],
        'learned_weights_unlearned': False, 'promotion_authorized': False,
    }


class TrainingAncestry:
    """Uses the owning SQLiteTrainingStore connection and its ingestion transaction."""

    @contextmanager
    def _lineage_transaction(self):
        self.connection.execute('BEGIN IMMEDIATE')
        try:
            yield
            self.connection.commit()
        except BaseException:
            self.connection.rollback()
            raise

    def _register_artifact(self, kind, identity, manifest, dependencies):
        previous = self.connection.execute(
            'SELECT manifest FROM training_artifacts WHERE kind=? AND identity=?', (kind, identity)).fetchone()
        raw = canonical(manifest)
        if previous is not None:
            require(previous[0] == raw, 'TRAINING_ANCESTRY_CONFLICT')
            return identity
        self.connection.execute('INSERT INTO training_artifacts VALUES (?,?,?)', (kind, identity, raw))
        self.connection.executemany('INSERT INTO training_dependencies VALUES (?,?,?,?)',
                                    ((kind, identity, role, item) for role, item in sorted(set(dependencies))))
        return identity

    def _register_admitted_record(self, record, receipt):
        identity = record['record_digest']
        require(type(receipt) is dict and receipt.get('record_digest') == identity, 'TRAINING_ADMISSION_BINDING')
        refs = receipt.get('dependencies')
        require(type(refs) is dict and {'proof', 'checker', 'exposure', 'generation', 'contract', 'request', 'source'} <= set(refs),
                'TRAINING_ADMISSION_DEPENDENCIES')
        dependencies = set()
        for role, values in refs.items():
            require(type(role) is str and role and role not in {'record', 'dataset', 'dataset-export', 'checkpoint'},
                    'TRAINING_ADMISSION_DEPENDENCIES')
            values = [values] if type(values) is str else values
            require(type(values) is list and values and all(type(v) is str and v for v in values), 'TRAINING_ADMISSION_DEPENDENCIES')
            dependencies.update((role, v) for v in values)
            if role == 'custody_source':
                dependencies.update(('source', value) for value in values)
        dependencies.update((('generation', record['generation']['generation_id']),
                             ('source', record['source']['source_digest']), ('source', record['source']['root_digest']),
                             ('contract', record['task']['contract_digest']), ('request', record['task']['request_digest']),
                             ('exposure', record['exposure']['exposure_id'])))
        for key in ('source_observation_id', 'record_id', 'specimen_identity'):
            if record['source'].get(key):
                dependencies.add(('source', record['source'][key]))
        manifest = {'record_digest': identity, 'record_id': record['record_id'],
                    'reward_event_id': record['reward_eligibility']['reward_event_id'],
                    'dependencies': [list(ref) for ref in sorted(dependencies)]}
        previous = self.connection.execute('SELECT record, admission FROM training_admitted_records WHERE identity=?',
                                           (identity,)).fetchone()
        if previous is None:
            self._register_artifact('record', identity, manifest, dependencies)
            self.connection.execute('INSERT INTO training_admitted_records VALUES (?,?,?)',
                                    (identity, canonical(record), canonical(receipt)))
        else:
            # Renewed snapshots can change the timestamp and custody view.
            # Scientific inputs, exact row and signed authorities stay bound.
            oldest = decode(previous[1])
            dynamic = {'trust_snapshot', 'custody'}
            require(previous[0] == canonical(record) and
                    {k: v for k, v in oldest['dependencies'].items() if k not in dynamic} ==
                    {k: v for k, v in refs.items() if k not in dynamic}, 'TRAINING_ANCESTRY_CONFLICT')
            self.connection.executemany('INSERT OR IGNORE INTO training_dependencies VALUES (?,?,?,?)',
                                        (('record', identity, role, item) for role, item in sorted(dependencies)))
        self.connection.execute('INSERT OR IGNORE INTO training_admission_history VALUES (?,?,?)',
                                (identity, receipt['admission_digest'], canonical(receipt)))

    def current_training_use(self, kind, identity, *, withdrawn=()):
        """Read one consistent view, including all withdrawals in transitive ancestry."""
        require(type(withdrawn) in (frozenset, set, tuple, list)
                and all(type(i) is str for i in withdrawn), 'TRAINING_WITHDRAWAL')
        rows = self.connection.execute('''
            WITH RECURSIVE ancestors(kind, identity) AS (
                SELECT kind, identity FROM training_artifacts WHERE kind=? AND identity=?
                UNION
                SELECT d.parent_kind, d.parent FROM training_dependencies d JOIN ancestors a
                  ON d.kind=a.kind AND d.identity=a.identity
            )
            , blocked(kind,identity,reason) AS (
                SELECT w.* FROM training_withdrawals w JOIN ancestors a
                ON w.kind=a.kind AND w.identity=a.identity
                UNION SELECT a.kind,a.identity,'WITHDRAWN_FROM_CURRENT_TRUST' FROM ancestors a
                JOIN json_each(?) revoked ON revoked.value=a.identity
            )
            SELECT root.manifest, b.kind,b.identity,b.reason FROM training_artifacts root
            LEFT JOIN blocked b ON 1=1
            WHERE root.kind=? AND root.identity=? ORDER BY b.kind,b.identity,b.reason
        ''', (kind, identity, canonical(sorted(set(withdrawn))).decode('ascii'), kind, identity)).fetchall()
        require(bool(rows), 'UNKNOWN_TRAINING_ARTIFACT')
        manifest = decode(rows[0][0])
        withdrawn = [{'kind': row[1], 'identity': row[2], 'reason': row[3]} for row in rows if row[1] is not None]
        return {'kind': kind, 'identity': identity, 'usable': not withdrawn, 'withdrawals': withdrawn,
                'parents': manifest.get('parents', []), 'manifest': manifest}

    def _require_current_inputs(self, kind, identities, withdrawn=()):
        for identity in identities:
            require(type(identity) is str and identity, 'TRAINING_INPUT_IDENTITY')
            require(self.current_training_use(kind, identity, withdrawn=withdrawn)['usable'], 'TRAINING_INPUT_WITHDRAWN')

    def register_dataset(self, record_digests, *, withdrawn=()):
        """Freeze an ordered release of externally admitted, currently usable records."""
        require(type(record_digests) in (list, tuple) and record_digests, 'EMPTY_TRAINING_RELEASE')
        records = list(record_digests)
        require(all(type(i) is str for i in records) and len(records) == len(set(records)), 'TRAINING_RELEASE_MEMBERS')
        manifest = {'format': 'scicert-training-release/1', 'records': records}
        identity = raw_digest(canonical(manifest))
        with self._lineage_transaction():
            self._require_current_inputs('record', records, withdrawn)
            self._register_artifact('dataset', identity, manifest, [('record', i) for i in records])
            require(self.current_training_use('dataset', identity, withdrawn=withdrawn)['usable'], 'TRAINING_INPUT_WITHDRAWN')
        return identity

    def register_checkpoint(
        self, checkpoint_bytes, *, datasets=(), parents=(), baseline=False, withdrawn=(), dataset_exports=(),
    ):
        """Bind exact checkpoint bytes to previously registered data and model inputs."""
        require(type(checkpoint_bytes) is bytes and checkpoint_bytes, 'CHECKPOINT_BYTES_REQUIRED')
        return self._record_checkpoint(raw_digest(checkpoint_bytes), len(checkpoint_bytes), datasets, parents,
                                       baseline, withdrawn, dataset_exports)

    def register_checkpoint_file(
        self, path, *, datasets=(), parents=(), baseline=False, withdrawn=(), dataset_exports=(),
    ):
        """Hash an immutable file incrementally. Weights can exceed working memory."""
        digest = hashlib.sha256()
        size = 0
        with open(path, 'rb') as stream:
            before = os.fstat(stream.fileno())
            for chunk in iter(lambda: stream.read(1024 * 1024), b''):
                digest.update(chunk)
                size += len(chunk)
            after = os.fstat(stream.fileno())
            require(size == before.st_size == after.st_size and before.st_mtime_ns == after.st_mtime_ns
                    and before.st_ctime_ns == after.st_ctime_ns, 'CHECKPOINT_FILE_CHANGED')
        require(size > 0, 'CHECKPOINT_BYTES_REQUIRED')
        return self._record_checkpoint('sha256:' + digest.hexdigest(), size, datasets, parents, baseline, withdrawn,
                                       dataset_exports)

    def _record_checkpoint(self, identity, size, datasets, parents, baseline, withdrawn, dataset_exports):
        require(type(baseline) is bool and type(datasets) in (tuple, list) and type(parents) in (tuple, list) and
                type(dataset_exports) in (tuple, list),
                'CHECKPOINT_ANCESTRY')
        datasets, parents, dataset_exports = list(datasets), list(parents), list(dataset_exports)
        require(all(type(i) is str for i in datasets + parents + dataset_exports) and
                len(set(datasets)) == len(datasets) and len(set(parents)) == len(parents) and
                len(set(dataset_exports)) == len(dataset_exports), 'CHECKPOINT_ANCESTRY')
        require((not parents and not datasets) if baseline else bool(datasets or parents), 'CHECKPOINT_ANCESTRY')
        require(identity not in parents, 'CHECKPOINT_ANCESTRY_CYCLE')
        manifest = {'format': 'scicert-training-checkpoint/1', 'checkpoint': identity, 'byte_length': size,
                    'host_supplied_baseline': baseline, 'datasets': datasets, 'parents': parents}
        with self._lineage_transaction():
            self._require_current_inputs('dataset', datasets, withdrawn)
            self._require_current_inputs('checkpoint', parents, withdrawn)
            dependencies = [('dataset', item) for item in datasets] + [('checkpoint', item) for item in parents]
            if dataset_exports:
                released = []
                for export in dataset_exports:
                    state = self.current_training_use('dataset-export', export, withdrawn=withdrawn)
                    require(state['usable'], 'TRAINING_INPUT_WITHDRAWN')
                    exported = state['manifest']
                    require(raw_digest(canonical(exported)) == export, 'TRAINING_EXPORT_INTEGRITY')
                    released.append(exported['dataset'])
                require(released == datasets, 'TRAINING_EXPORT_DATASET_MISMATCH')
                manifest['dataset_exports'] = dataset_exports
                dependencies.extend(('dataset-export', item) for item in dataset_exports)
            self._register_artifact('checkpoint', identity, manifest, dependencies)
            require(self.current_training_use('checkpoint', identity, withdrawn=withdrawn)['usable'], 'TRAINING_INPUT_WITHDRAWN')
        return identity

    def read_dataset(self, identity, *, admission, withdrawn=(), expected_custody=None):
        """Release records after a fresh independent decision and a final atomic ancestry check."""
        from .training_admission import TrainingAdmission, validated_admission
        require(type(admission) is TrainingAdmission, 'TRAINING_ADMISSION_RESOLVER')
        with self._lineage_transaction():
            state = self.current_training_use('dataset', identity, withdrawn=withdrawn)
            require(state['usable'], 'TRAINING_INPUT_WITHDRAWN')
            require(raw_digest(canonical(state['manifest'])) == identity, 'TRAINING_RELEASE_INTEGRITY')
            records = []
            for key in state['manifest']['records']:
                row = self.connection.execute('SELECT record, admission FROM training_admitted_records WHERE identity=?',
                                              (key,)).fetchone()
                require(row is not None, 'TRAINING_ADMISSION_REQUIRED')
                record, receipt = map(decode, row)
                require(receipt.get('record_digest') == record.get('record_digest') == key
                        and raw_digest(row[0]) == receipt.get('record_bytes_digest')
                        and raw_digest(canonical({k: v for k, v in receipt.items() if k != 'admission_digest'})) == receipt.get('admission_digest')
                        and raw_digest(canonical({k: v for k, v in record.items() if k != 'record_digest'})) == key,
                        'TRAINING_RECORD_INTEGRITY')
                records.append({'record': record, 'admission': receipt})
        # The host resolver may open the custody database. Do not hold the write
        # lock during proof checking or while resolving inputs in that database.
        for row in records:
            record = row['record']
            token = TrainingAdmission.admit(admission, canonical(record), expected_custody=expected_custody)
            fresh = validated_admission(token, record['record_digest'])
            require(fresh['custody']['authenticated_training_exposure'] is True
                    and fresh['generation_lock']['authenticated_reward_policy'] is True,
                    'TRAINING_ADMISSION_AUTHORITY_REQUIRED')
            row['original_admission_digest'] = row['admission']['admission_digest']
            row['admission'] = fresh
        with self._lineage_transaction():
            for row in records:
                self._register_admitted_record(row['record'], row['admission'])
            self._require_current_inputs('dataset', [identity], withdrawn)
        return {'identity': identity, 'manifest': state['manifest'], 'rows': records}

    def export_dataset(self, identity, *, admission, trust, now, max_age):
        """Publish the exact ordered batch under one host-selected current trust snapshot."""
        from .training_import import export_training_records

        require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), 'TRAINING_EXPORT_TRUST_SNAPSHOT')
        snapshot = trust.identity()
        unavailable = trust.withdrawn | trust.advisories
        materialized = self.read_dataset(
            identity, admission=admission, withdrawn=unavailable,
            expected_custody=(snapshot, now, max_age),
        )
        batch = export_training_records(row['record'] for row in materialized['rows'])
        manifest = {
            'format': 'scicert-training-dataset-export/1', 'dataset': materialized['identity'],
            'batch_digest': batch['batch_digest'], 'trust_snapshot': snapshot,
            'records': [
                {
                    'record_digest': row['record']['record_digest'],
                    'admission_digest': row['admission']['admission_digest'],
                    'original_admission_digest': row['original_admission_digest'],
                    'exposure': row['record']['exposure']['exposure_id'],
                    'generation': row['record']['generation']['generation_id'],
                    'source_dependencies': row['admission']['dependencies']['source'],
                }
                for row in materialized['rows']
            ],
            'qualification_status': 'NOT_QUALIFIED',
        }
        exported = raw_digest(canonical(manifest))
        with self._lineage_transaction():
            self._require_current_inputs('dataset', [identity], unavailable)
            self._register_artifact('dataset-export', exported, manifest,
                                    [('dataset', identity), ('trust_snapshot', snapshot)])
            self._require_current_inputs('dataset-export', [exported], unavailable)
        return {'identity': exported, 'manifest': manifest, 'batch': batch}

    def withdraw_training_use(self, kind, identity, reason):
        """Permanently quarantine this input for future use, including subsequent imports."""
        require(all(type(v) is str and v for v in (kind, identity, reason)), 'TRAINING_WITHDRAWAL')
        with self._lineage_transaction():
            self.connection.execute('INSERT OR IGNORE INTO training_withdrawals VALUES (?,?,?)', (kind, identity, reason))
            affected = self.connection.execute('''
                WITH RECURSIVE affected(kind, identity) AS (
                    VALUES (?,?) UNION
                    SELECT d.kind, d.identity FROM training_dependencies d JOIN affected a
                      ON d.parent_kind=a.kind AND d.parent=a.identity
                ) SELECT a.kind,a.identity FROM affected a JOIN training_artifacts t
                    ON t.kind=a.kind AND t.identity=a.identity ORDER BY a.kind,a.identity
            ''', (kind, identity)).fetchall()
        return {'kind': kind, 'identity': identity, 'reason': reason,
                'affected': [{'kind': k, 'identity': i} for k, i in affected], 'learned_weights_unlearned': False}

    def record_non_promotion(self, request_raw, attestation, attachments, *, adopted_request_sha256,
                             reviewer, trust, now, max_age):
        """Record an authorized decision to keep an affected checkpoint quarantined."""
        require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), 'STALE_TRUST_SNAPSHOT')
        identity = adopted_request_sha256
        request = _non_promotion_request(
            request_raw, attestation, attachments, identity=identity, reviewer=reviewer,
            trust=trust, now=now, max_age=max_age,
        )
        evidence = (request['checkpoint'], request_raw, canonical(attestation),
                    attachment_bytes(attestation['signature'], attachments))
        with self._lineage_transaction():
            state = self.current_training_use('checkpoint', request['checkpoint'])
            previous = self.connection.execute(
                'SELECT checkpoint,request,attestation,signature FROM training_non_promotion WHERE identity=?',
                (identity,),
            ).fetchone()
            if previous is not None:
                require(previous == evidence, 'IDEMPOTENCY_CONFLICT')
                return {'status': 'EXISTING', 'receipt': _non_promotion_receipt(identity, request, attestation, state)}
            require(not state['usable'] and state['withdrawals'] == request['withdrawals'],
                    'TRAINING_NON_PROMOTION_WITHDRAWAL_SCOPE')
            self.connection.execute('INSERT INTO training_non_promotion VALUES (?,?,?,?,?)', (identity, *evidence))
        return {'status': 'RECORDED', 'receipt': _non_promotion_receipt(identity, request, attestation, state)}

    def read_non_promotion(self, identity, *, reviewer, trust, now, max_age):
        """Reauthenticate the original decision and report its current durable scope."""
        require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), 'STALE_TRUST_SNAPSHOT')
        with self._lineage_transaction():
            stored = self.connection.execute(
                'SELECT checkpoint,request,attestation,signature FROM training_non_promotion WHERE identity=?',
                (identity,),
            ).fetchone()
            require(stored is not None, 'TRAINING_NON_PROMOTION_UNKNOWN')
            checkpoint, raw, envelope, signature = stored
            attestation = decode(envelope)
            signature_ref = attestation.get('signature') if type(attestation) is dict else None
            require(type(signature_ref) is dict and type(signature_ref.get('sha256')) is str,
                    'TRAINING_NON_PROMOTION_ORIGINAL')
            attachments = {identity: raw, signature_ref['sha256']: signature}
            request = _non_promotion_request(
                raw, attestation, attachments, identity=identity, reviewer=reviewer,
                trust=trust, now=now, max_age=None,
            )
            require(request['checkpoint'] == checkpoint, 'TRAINING_NON_PROMOTION_ORIGINAL')
            state = self.current_training_use('checkpoint', checkpoint)
        return _non_promotion_receipt(identity, request, attestation, state)
