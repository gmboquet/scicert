"""Private key and complete, blind final table for every frozen scientific control."""
from dataclasses import asdict, dataclass
from threading import Lock

from ..core.codec import raw_digest
from ..core.errors import VerificationError, require
from ..language.v1.compiler import digest
from ..policy.trust_snapshot import TrustSnapshot
from .blind_editors import Access, Score, VERDICTS, _proof
from .editor_frame import opaque
from .resources import address


@dataclass(frozen=True)
class Job:
    token: str
    model: object
    assessment: str
    rule: str


class Adjudication:
    """Custodian only. Give solvers Jobs and give the scorer anonymous outputs, never this object."""
    def __init__(self, design, history, freeze, roster, *, feedback=None, feedback_pins=(), earliest=0):
        self._design, self._history, self._freeze = design, history, freeze
        self._roster, self._lock = dict(roster), Lock()
        self._issued, self._closed, self._time = None, False, earliest
        self._feedback = None if feedback is None else dict(feedback)
        self._map = {}
        self._pins = {freeze, design.rule, design.assessment, design.policy.identity,
                      design.plan.identity, design.parent.identity, design.engine,
                      design.policy.custody, design.policy.judge, *design.development,
                      *(v.identity for v in roster.values()), *(v.model.identity for v in roster.values()),
                      *feedback_pins}

    @property
    def head(self):
        return self._history.head

    def _check(self, access):
        require(type(access) is Access and access.head == self.head and type(access.trust) is TrustSnapshot
                and access.trust.fresh(access.now, access.max_age) and access.now >= self._time
                and not self._closed, "SCIENCE_BLIND_CUSTODY")
        require(self._pins.isdisjoint(access.trust.withdrawn | access.trust.advisories), "SCIENCE_WITHDRAWN")

    def authorization(self):
        d = self._design
        return dict(format="scicert-scientific-authorization/1", freeze=self._freeze,
                    design=digest(d.registration()), key=d.key_commitment, rule=d.rule,
                    assessment=d.assessment, expected=len(self._roster))

    def issue(self, secret, *, access, permission):
        with self._lock:
            self._check(access)
            d = self._design
            require(self._issued is None and type(secret) is bytes and len(secret) == 32
                    and raw_digest(secret) == d.key_commitment, "SCIENCE_BLIND_KEY")
            grant = _proof(None, access, permission, self.authorization(), d.custodian, "protocol-commitment",
                           self._time)
            mapping = {opaque(secret, "scientific-final", self._freeze, *cell): cell for cell in self._roster}
            require(len(mapping) == len(self._roster), "SCIENCE_DUPLICATE_TOKEN")
            jobs = tuple(Job(token, self._roster[mapping[token]].model, d.assessment, d.rule)
                         for token in sorted(mapping))
            self._issued = self._history.append("blind", dict(approval=grant, issued_at=access.now,
                roster=[dict(token=j.token, model=j.model.identity) for j in jobs]))
            self._time, self._map = access.now, mapping
            self._pins.update([grant, self._issued])
            return jobs

    def statement(self, results):
        require(self._issued is not None and type(results) is tuple and len(results) == len(self._map)
                and all(type(s) is Score and address(s.token) and type(s.status) is str and s.status in VERDICTS
                        and address(s.result) for s in results)
                and {s.token for s in results} == self._map.keys(), "SCIENCE_TABLE")
        return dict(format="scicert-scientific-blind-table/1", issue=self._issued, rule=self._design.rule,
                    assessment=self._design.assessment,
                    scores=[asdict(s) for s in sorted(results, key=lambda x: x.token)])

    def close(self, results, *, access, proof, bounded_plan=None, read_score=None):
        require((bounded_plan is None and read_score is None) or
                (type(bounded_plan) is bytes and raw_digest(bounded_plan) == self._design.rule and callable(read_score)),
                "SCIENTIFIC_PAIRED_RULE")
        with self._lock:
            self._check(access)
            statement = self.statement(results)
            require({s.result for s in results}.isdisjoint(access.trust.withdrawn | access.trust.advisories),
                    "SCIENCE_WITHDRAWN_SCORE")
            seal = _proof(None, access, proof, statement, self._design.assessor, "review", self._time)
            key = self._history.append("signed-table", dict(receipt=seal, statement=statement))
            self._closed = True
            rows = []
            for item in statement["scores"]:
                seed, generation, arm = self._map[item["token"]]
                version = self._roster[seed, generation, arm]
                rows.append(dict(**item, arm=arm, generation=generation, seed=seed,
                                 model=version.model.identity, procedure=version.procedure.identity))
            opening = self._history.append("identified", dict(table=key, rows=rows))
            result = dict(rows=rows, sealed=key, opening=opening, rule=self._design.rule,
                          assessment=self._design.assessment, superiority=False, promotion_authorized=False)
            if self._feedback is not None:
                result["parent_feedback"] = dict(self._feedback)
            if bounded_plan is None:
                return result
            from .scientific_paired_bounds import assess_opened

            try:
                comparison = assess_opened(result, bounded_plan, read_score=read_score)
            except VerificationError as error:
                comparison = {"improvement": "INCONCLUSIVE", "reason": error.code, "opening": opening,
                              "scientific_validation_established": False}
            inference = self._history.append("bounded-contrasts", dict(opening=opening, comparison=comparison))
            return {**result, "bounded_contrasts": comparison, "inference_record": inference}
