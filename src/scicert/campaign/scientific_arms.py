"""Prospective, paired physical-model search with separate warning and procedure controls."""
from __future__ import annotations

from dataclasses import asdict, dataclass, replace

from ..core.errors import require
from ..language.v1.compiler import canonical, digest
from ..language.v1.edits import EditPolicy
from ..language.v1.proposal_exchange import TOOL, Evidence, Opportunity
from ..language.v1.scientific_proposals import LIMITS, PolicySource
from .paired_search import Diagnostic, ranked_prompt
from .resources import Plan, address, label, natural

ARMS = ("A", "B", "C", "permuted", "unchanged", "physics", "warning", "procedure")
COMMON_ONLY = frozenset({"A", "B", "unchanged"})
RESTRICT = {"physics": {"refinement", "parameter", "state", "closure", "process"},
            "warning": {"warning"}, "procedure": {"procedure"}}
ENDPOINTS = ("component_error", "normalized_physical_error", "useful_fraction",
             "false_count", "short_count")


@dataclass(frozen=True)
class Release:
    """One development signal and the eligible earlier evidence behind its ranking."""
    stratum: str
    common: int
    available: int
    cutoff: int
    diagnoses: tuple[Diagnostic, ...]

    def material(self, *, common_only=False):
        require(address(self.stratum) and type(self.common) is int and abs(self.common) < 2**50
                and natural(self.available) and natural(self.cutoff) and self.available <= self.cutoff
                and type(self.diagnoses) is tuple and len(self.diagnoses) <= 12
                and all(type(d) is Diagnostic and abs(d.signal) < 2**50 for d in self.diagnoses),
                "SCIENCE_RELEASE")
        if common_only:
            require(not self.diagnoses, "SCIENCE_RELEASE")
            record = dict(format="scicert-development-prompt/1", stratum=self.stratum,
                          task=digest({"common": self.common}), diagnoses=[])
        else:
            require(self.diagnoses, "SCIENCE_RELEASE")
            _, record = ranked_prompt(canonical({"common": self.common}), self.stratum, self.diagnoses)
        return {**record, "available": self.available, "cutoff": self.cutoff}


@dataclass(frozen=True)
class Outcome:
    """Same frozen development judgment in every arm before the additional veto.

    Signed improvements are integer ticks in the adopted component, error
    and useful-fraction scales. Harms are candidate minus baseline counts.
    """
    record: str
    parent: str
    candidate: str
    mandatory: bool
    veto: bool
    supported: bool
    component_gain: int
    error_reduction: int
    useful_gain: int
    extra_false: int
    extra_short: int

    def __post_init__(self):
        require(all(map(address, (self.record, self.parent, self.candidate)))
                and all(type(x) is bool for x in (self.mandatory, self.veto, self.supported))
                and all(type(x) is int and abs(x) < 2**50 for x in
                        (self.component_gain, self.error_reduction, self.useful_gain,
                         self.extra_false, self.extra_short)), "SCIENCE_JUDGMENT")

    def verdict(self, arm):
        require(arm in ARMS, "SCIENCE_ARM")
        if not self.mandatory:
            return "MANDATORY"
        if not self.supported:
            return "INCOMPARABLE"
        if self.extra_false > 0 or self.extra_short > 0:
            return "HARM"
        if self.error_reduction < 0 or self.useful_gain < 0 or self.component_gain < 0:
            return "REGRESSION"
        if max(self.error_reduction, self.useful_gain) == 0:
            return "NO_STRICT_GAIN"
        if arm != "A" and self.veto:
            return "VV_VETO"
        return "PASS"


@dataclass(frozen=True)
class Design:
    parent: PolicySource
    policy: EditPolicy
    plan: Plan
    engine: str
    releases: tuple[Release, ...]
    donors: tuple[int, ...]
    development: tuple[str, ...]
    assessment: str
    rule: str
    custodian: str
    assessor: str
    key_commitment: str
    feedback_reviewer: str | None = None
    initial_parent_evidence: str | None = None

    @property
    def width(self):
        return self.plan.rounds * self.plan.slots

    def registration(self):
        p, policy = self.plan, self.policy
        require(type(p) is Plan and type(policy) is EditPolicy and type(self.parent) is PolicySource
                and policy.task == self.parent.identity and policy.limits == LIMITS
                and policy.budget == p.identity and p.targets == (policy.comparison,)
                and p.stage == "scientific-search" and p.arms == ARMS and p.transitions == 2
                and self.width == self.parent.attempts and len(p.seeds) <= 128,
                "SCIENCE_PAIRED_PLAN")
        require(all(map(address, (self.engine, self.assessment, self.rule, self.key_commitment)))
                and label(self.assessor) and label(self.custodian) and self.assessor != self.custodian
                and self.engine != policy.judge
                and len(p.tools) == 1 and p.tools[0].name == TOOL and p.tools[0].implementation == self.engine
                and policy.tools == digest([asdict(t) for t in p.tools]), "SCIENCE_ROLES")
        cap = p.per_slot
        require(cap.tool_calls == 1 and cap.evidence_reads == 0 and cap.cpu_ms > 0
                and min(cap.input_tokens, cap.generated_tokens) > 0 and cap.credits == p.tools[0].price
                and cap.input_tokens+cap.generated_tokens <= p.context_window, "SCIENCE_BUDGET")
        domain = {c.node: c.kind for c in self.parent.choices}
        require(set(policy.sites) <= domain.keys() and all(any(domain[s] in group for s in policy.sites)
                for group in RESTRICT.values()), "SCIENCE_CONTROLS")
        n = p.transitions * self.width
        require(type(self.releases) is tuple and len(self.releases) == n
                and all(type(r) is Release for r in self.releases) and type(self.donors) is tuple
                and len(self.donors) == n and all(map(natural, self.donors))
                and sorted(self.donors) == list(range(n)), "SCIENCE_DONORS")
        bound = self.feedback_reviewer is not None
        require((not bound and self.initial_parent_evidence is None)
                or (label(self.feedback_reviewer) and self.feedback_reviewer not in
                    {self.assessor, self.custodian} and address(self.initial_parent_evidence)),
                "SCIENCE_PARENT_FEEDBACK_DESIGN")
        bodies = [r.material(common_only=bound) for r in self.releases]
        require(type(self.development) is tuple and len(set(self.development)) == len(self.development)
                and all(map(address, self.development)) and self.assessment not in self.development,
                "SCIENCE_INVENTORY")
        allowed = set(self.development)
        require(not bound or self.initial_parent_evidence in allowed, "SCIENCE_PARENT_FEEDBACK_DESIGN")
        for i, j in enumerate(self.donors):
            r, donor = self.releases[i], self.releases[j]
            require(i != j and i//self.width == j//self.width and r.stratum == donor.stratum
                    and donor.available <= r.cutoff and bodies[i]["task"] in allowed
                    and {d.basis for d in r.diagnoses} <= allowed
                    and {d.basis for d in r.diagnoses}.isdisjoint(d.basis for d in donor.diagnoses),
                    "SCIENCE_DEPENDENT_OR_LATE")
        manifest = dict(format="scicert-scientific-arms/1", parent=self.parent.manifest,
                    policy=policy.manifest, resources=p.manifest, engine=self.engine,
                    releases=bodies, donors=list(self.donors), inventory=list(self.development),
                    assessment=self.assessment, rule=self.rule, assessor=self.assessor, custodian=self.custodian,
                    key_commitment=self.key_commitment, endpoints=list(ENDPOINTS), maximum_extra_harm=0,
                    screens="mandatory-and-strict-with-additional-veto-except-A",
                    stopping="fixed-roster-first-strict-per-generation", cost="charge-full-reservation",
                    visibility="common-A-B-directed-C-within-stratum-permutation",
                    control_domains={k: sorted(v) for k, v in RESTRICT.items()})
        if bound:
            manifest["parent_feedback"] = dict(format="scicert-scientific-parent-feedback/1",
                                               reviewer=self.feedback_reviewer,
                                               initial=self.initial_parent_evidence)
        return manifest

    def offer(self, parent, cell, *, feedback=()):
        self.plan.accounts(cell)
        k = cell.round*self.plan.slots + cell.index
        i = cell.transition*self.width + k
        r = self.releases[i]
        selected = self.donors[i] if cell.arm == "permuted" else i
        bound = self.feedback_reviewer is not None
        evidence = [Evidence("common", "development", r.common, r.material(common_only=bound)["task"])]
        if cell.arm not in COMMON_ONLY:
            rows = feedback if bound else self.releases[selected].material()["diagnoses"]
            evidence.extend(Evidence(f"rank_{j+1}", item["kind"], item["signal"], item["basis"])
                            for j, item in enumerate(rows))
        domain = {c.node: c.kind for c in parent.choices}
        permitted = tuple(n for n in self.policy.sites if cell.arm not in RESTRICT
                          or domain[n] in RESTRICT[cell.arm])
        policy = replace(self.policy, task=parent.identity, sites=permitted)
        return Opportunity(parent, policy, self.engine, tuple(evidence), cell.seed, k, r.common)
