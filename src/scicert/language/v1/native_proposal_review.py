"""Apply a bounded proposal to an existing native study without copying its equations."""
from __future__ import annotations

from dataclasses import dataclass

from ...campaign.resources import address
from ...core.codec import raw_digest
from ...core.errors import require
from .compiler import decode_json, digest
from .edits import EditPolicy
from .parser import parse
from .proposal_exchange import Admission, Evidence
from .revision_study import Bundle, judgment, prepare as native, signal, values
from .scientific_proposals import PolicySource, prepare as policy


@dataclass(frozen=True)
class BoundReview:
    study: Bundle
    original: PolicySource
    strategy: str

    @property
    def manifest(self):
        return dict(format="scicert-native-proposal-review/1", reviewer=self.study.assessor.identity,
                    native=self.study.identity, source=raw_digest(self.study.original),
                    strategy=self.strategy, parent=self.original.identity, sites=list(self.study.sites))

    @property
    def identity(self):
        return digest(self.manifest)

    def material(self, generation, index, *, directed, adopted):
        """Evaluator-only derivation and accounting. Pass only the public evidence to the producer."""
        require(adopted == self.identity and type(generation) is int and generation in (0, 1)
                and type(index) is int and 0 <= index < 16 and type(directed) is bool, "NATIVE_OPPORTUNITY")
        answer, body, meter = self.study.call("diagnose", generation=generation, ordinal=index)
        checked = signal(answer, body)
        common = decode_json(checked.common)["common"]
        rows = [Evidence("common", "development", common, raw_digest(checked.common))]
        if directed:
            rows.append(Evidence("diagnosis", "diagnostic", checked.diagnostic, checked.source))
        return common, tuple(rows), dict(event=body, cost=meter, study=self.identity,
                                         stratum=checked.stratum, directed=directed)

    def assess(self, parent, candidate, generation, control, *, adopted):
        """Exact development judgment from the pre-existing law, with no target substitution."""
        require(adopted == self.identity and type(control) is EditPolicy
                and type(parent) is PolicySource and type(candidate) is PolicySource
                and control.task == parent.identity and control.judge == self.study.assessor.identity
                and control.comparison == self.identity and type(generation) is int and generation in (0, 1)
                and parent.procedure == self.original.procedure and parent.choices == self.original.choices,
                "NATIVE_SCIENTIFIC_SCOPE")
        before, after = (values(p.model, self.study.sites) for p in (parent, candidate))
        changed = [k for k, (a,b) in enumerate(zip(before, after, strict=True)) if a != b]
        require(len(changed) == 1, "NATIVE_SCIENTIFIC_EDIT")
        # Recreate both the active parent and its one-site child from independently adopted bytes.
        baseline = values(self.original.model, self.study.sites)
        original = self.original.model.source
        for name, a, b in zip(self.study.sites, baseline, before, strict=True):
            require(any(x.node == name and x.value == b for x in self.original.choices), "NATIVE_SCIENTIFIC_MODE")
            if a != b:
                old = f"let {name} = {a};".encode()
                require(original.count(old) == 1, "NATIVE_SCIENTIFIC_BINDING")
                original = original.replace(old, f"let {name} = {b};".encode())
        require(parent == policy(original + self.original.source[len(self.original.model.source):]) and
                decode_json(parent.state) == dict(zip(self.study.sites, before, strict=True)),
                "NATIVE_SCIENTIFIC_PARENT")
        i = changed[0]
        modes = [x for x in parent.choices if x.node == self.study.sites[i] and x.value == after[i]]
        require(len(modes) == 1 and parent.candidate(modes[0], control)[0] == candidate,
                "NATIVE_SCIENTIFIC_CHILD")
        answer, event, cost = self.study.call("compare", before=before, after=after, generation=generation)
        verdict, admissible, veto = judgment(answer)
        return dict(reviewer=self.study.assessor.identity, parent=parent.identity, candidate=candidate.identity,
                    control=control.identity, outcome=verdict, admissible=admissible, veto=veto,
                    event=event, cost=cost, independent_assessment=False)

    def evaluator(self, parent, generation, control, *, adopted, record):
        """Host callback for one directed opportunity. Retain originals before returning a judgment."""
        require(callable(record), "NATIVE_REVIEW_RECORD")

        def review(child, ticket):
            require(address(ticket), "NATIVE_REVIEW_TICKET")
            body = dict(self.assess(parent, child, generation, control, adopted=adopted), ticket=ticket)
            pin = digest(body)
            require(record(body) == pin, "NATIVE_REVIEW_RECORD")
            ok = body["admissible"] and not body["veto"] and body["outcome"] == "BETTER"
            reason = "VETO" if body["veto"] else body["outcome"]
            return Admission(body["reviewer"], child.identity, ok, reason, pin)
        return review


def bind(source, strategy, dependencies=()):
    """Bind an ordinary SciCert policy module starting at proposal_control to the native scalar sites."""
    study = native(source, dependencies)
    require(type(strategy) is bytes, "NATIVE_STRATEGY")
    controller = parse(strategy)
    first = controller.declarations[0] if controller.declarations else None
    require(first is not None and first.kind == "let"
            and first["name"] == "proposal_control", "NATIVE_STRATEGY")
    tag = f'let proposal_origin = "{study.identity}";\n'.encode()
    initial = policy(study.artifact.source + tag + strategy[first.span.start:])
    require({x.node for x in initial.choices} == set(study.sites) and initial.attempts == 16
            and all(c.kind != "procedure" for c in initial.choices), "NATIVE_SITES")
    return BoundReview(study, initial, raw_digest(strategy))
