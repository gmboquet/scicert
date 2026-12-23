"""Admit a development-only feedback batch against the last completed parent slate."""
from dataclasses import replace

from ..core.errors import require
from ..evidence.attestations import attachment_bytes, attestation_dependencies, require_independent_reviewer
from ..language.v1.compiler import canonical
from ..policy.trust_snapshot import TrustSnapshot
from .blind_editors import Access, Proof, _proof
from .paired_search import Diagnostic
from .resources import address, identity, natural
from .scientific_arms import COMMON_ONLY

FORMAT = "scicert-scientific-parent-feedback/1"


def parent_request(registration, head, transition, parents):
    return dict(format=FORMAT, registration=registration, head=head, transition=transition, parents=[
        dict(seed=seed, parent=parent, parent_evidence=evidence)
        for seed, parent, evidence in sorted(set(parents))
    ])


def admit(design, request, feedback, access, earliest):
    require(type(access) is Access and access.head == request["head"]
            and type(access.trust) is TrustSnapshot and access.trust.fresh(access.now, access.max_age)
            and access.now >= earliest, "SCIENCE_PARENT_FEEDBACK_ACCESS")
    audit = dict(request=request, received_at=access.now, trust=access.trust.identity(),
                 statement=None, proof=None, authorities=[], late=[])
    if feedback is None:
        return {}, audit, (), set()

    require(type(feedback) is tuple and len(feedback) == 2, "SCIENCE_PARENT_FEEDBACK_RELEASE")
    statement, proof = feedback
    require(type(statement) is dict and set(statement) == {*request, "releases"}
            and identity({k: statement[k] for k in request}) == identity(request)
            and type(statement["releases"]) is list
            and len(statement["releases"]) <= len(request["parents"]) * design.width,
            "SCIENCE_PARENT_FEEDBACK_RELEASE")
    participants = {design.feedback_reviewer, design.custodian, design.assessor}
    issuers = access.trust.issuers
    require(participants <= issuers.keys(), "SCIENCE_PARENT_FEEDBACK_SIGNERS")
    require_independent_reviewer(issuers, design.feedback_reviewer, design.custodian, design.assessor)
    withdrawn = access.trust.withdrawn | access.trust.advisories
    require(type(proof) is Proof and type(proof.attachments) is dict, "SCIENCE_PARENT_FEEDBACK_PROOF")
    pin = _proof(None, access, proof, statement, design.feedback_reviewer, "review", earliest)
    require({pin, request["registration"], request["head"]}.isdisjoint(withdrawn),
            "SCIENCE_PARENT_FEEDBACK_WITHDRAWN")
    originals = (canonical(proof.envelope), *(attachment_bytes(proof.envelope[key], proof.attachments)
                                               for key in ("payload", "signature")))
    audit.update(statement=identity(statement), proof=pin)

    parents = {(row["seed"], row["parent"], row["parent_evidence"]) for row in request["parents"]}
    releases, seen, data_pins = {}, set(), set()
    allowed = set(design.development)
    for row in statement["releases"]:
        require(type(row) is dict and set(row) == {"seed", "parent", "parent_evidence", "slot",
                                                     "available", "diagnoses"}
                and natural(row["seed"]) and address(row["parent"]) and address(row["parent_evidence"])
                and natural(row["slot"]) and row["slot"] < design.width and natural(row["available"])
                and type(row["diagnoses"]) is list and 1 <= len(row["diagnoses"]) <= 12,
                "SCIENCE_PARENT_FEEDBACK_ROW")
        parent = row["seed"], row["parent"], row["parent_evidence"]
        index = request["transition"] * design.width + row["slot"]
        key = (*parent, index)
        require(parent in parents and key not in seen, "SCIENCE_PARENT_FEEDBACK_PARENT")
        seen.add(key)
        diagnoses = []
        for item in row["diagnoses"]:
            require(type(item) is dict and set(item) == {"kind", "priority", "signal", "basis"},
                    "SCIENCE_PARENT_FEEDBACK_DIAGNOSTIC")
            diagnoses.append(Diagnostic(**item))
        bases = {d.basis for d in diagnoses}
        require(len(bases) == len(diagnoses) and bases <= allowed | {parent[2]}
                and {parent[1], parent[2], *bases}.isdisjoint(withdrawn | {design.assessment}),
                "SCIENCE_PARENT_FEEDBACK_BASIS")
        base = design.releases[index]
        require(max(base.available, row["available"]) <= proof.envelope["issued_at"],
                "SCIENCE_PARENT_FEEDBACK_ORDER")
        if access.now > base.cutoff:
            audit["late"].append(dict(seed=parent[0], parent=parent[1], parent_evidence=parent[2],
                                      slot=row["slot"]))
            continue
        release = replace(base, available=max(base.available, row["available"]), diagnoses=tuple(diagnoses))
        releases[key] = release.material()["diagnoses"]
        data_pins.update({parent[1], parent[2], *bases})
    if releases:
        review_pins = attestation_dependencies(proof.envelope, issuers[design.feedback_reviewer])
        data_pins.update({pin, audit["statement"], *review_pins})
        audit["authorities"] = sorted(review_pins)
    return releases, audit, originals, data_pins


def select(design, releases, cell, parent, evidence):
    """Keep ordinary access fixed and use the same parent's donor in the shuffled arm."""
    if cell.arm in COMMON_ONLY:
        return (), "COMMON"
    i = (cell.transition * design.width) + cell.round * design.plan.slots + cell.index
    key = cell.seed, parent, evidence
    own = releases.get((*key, i))
    if own is None:
        return (), "OPEN_PARENT_FEEDBACK"
    if cell.arm != "permuted":
        return own, "MATCHED_PARENT_FEEDBACK"
    donor = releases.get((*key, design.donors[i]))
    if donor is None or not {d["basis"] for d in own}.isdisjoint(d["basis"] for d in donor):
        return (), "OPEN_PARENT_FEEDBACK"
    return donor, "MATCHED_PARENT_DONOR"
