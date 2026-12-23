"""Paired partial orders on signed, opened editor blocks. Never an optimization score."""
from __future__ import annotations

from collections import Counter
from dataclasses import asdict, dataclass

from ..core.errors import require
from .blind_editors import BlindStudy, _proof
from .editor_frame import ARMS, FAMILIES, INTERFACES, SEEDS
from .editor_precision import Registration, lower_bound
from .resources import address, identity, natural
from .self_revision import FrozenEditors

CONTRASTS = ("successive", "unchanged", "direction", "total", "permutation", "veto")
CONTROLS = ("memory", "artifact")


def contrasts(g):
    require(type(g) is int and g in (1, 2), "EDITOR_GENERATION")
    candidate = f"C.{g}"
    return {
        "successive": (candidate, "E0" if g == 1 else "C.1"),
        "unchanged": (candidate, "unchanged"),
        "direction": (candidate, f"B.{g}"),
        "total": (candidate, f"A.{g}"),
        "permutation": (candidate, f"permuted.{g}"),
        "veto": (f"B.{g}", f"A.{g}"),
        "memory": (candidate, f"reset.{g}"),
        "artifact": (candidate, f"artifact.{g}"),
    }


@dataclass(frozen=True)
class Schedule:
    """Integer ticks on the clock specified by the common case and scoring policy."""

    makespan: int
    certified_lower: int
    feasible: bool
    certificate: str

    def __post_init__(self):
        require(natural(self.makespan) and natural(self.certified_lower)
                and self.certified_lower <= self.makespan and type(self.feasible) is bool
                and address(self.certificate), "EDITOR_SCHEDULE")

    def record(self):
        return asdict(self)


@dataclass(frozen=True)
class Archive:
    """Every exclusion carries a reviewer-verified contradiction. Opaque bytes stay visible."""

    alternatives: tuple[str, ...]
    exclusions: tuple[tuple[str, str], ...]
    ambiguous: tuple[str, ...]
    unexplained: tuple[str, ...]

    def __post_init__(self):
        for labels in (self.alternatives, self.ambiguous, self.unexplained):
            require(type(labels) is tuple and all(map(address, labels))
                    and tuple(sorted(set(labels))) == labels, "EDITOR_ARCHIVE")
        require(self.alternatives and type(self.exclusions) is tuple
                and all(type(e) is tuple and len(e) == 2 and all(map(address, e)) for e in self.exclusions)
                and tuple(sorted(self.exclusions)) == self.exclusions
                and len(dict(self.exclusions)) == len(self.exclusions)
                and set(dict(self.exclusions)) <= set(self.alternatives), "EDITOR_EXCLUSION")

    @property
    def surviving(self):
        # The opaque alternative is reserved, outside the set of excludable pins.
        return (set(self.alternatives) - set(dict(self.exclusions))) | {"unknown"}

    def record(self):
        return {"alternatives": list(self.alternatives), "exclusions": [list(e) for e in self.exclusions],
                "ambiguous": list(self.ambiguous), "unexplained": list(self.unexplained),
                "unknown_retained": True}


@dataclass(frozen=True)
class Measurement:
    """Evaluator file behind a signed score. Failures still require costs and harm disposition."""

    token: str
    case: str
    rule: str
    candidate: str
    audit: str
    credits: int
    elapsed_ms: int
    legal_information: bool
    hard_violation: bool
    observation: Schedule | Archive | None

    def __post_init__(self):
        require(all(map(address, (self.token, self.case, self.rule, self.candidate, self.audit)))
                and natural(self.credits) and natural(self.elapsed_ms)
                and type(self.hard_violation) is bool and self.legal_information is True
                and type(self.observation) in (Schedule, Archive, type(None)), "EDITOR_MEASUREMENT")
        if type(self.observation) is Schedule:
            require(self.observation.feasible or self.hard_violation, "EDITOR_FEASIBILITY")

    def record(self):
        return {"format": "scicert-editor-measurement/1", **asdict(self),
                "observation": self.observation.record() if self.observation is not None else None}

    @property
    def pin(self):
        return identity(self.record())


def relation(a, b):
    """Only substantive improvement can win. A pin is a reference, never a proof by itself."""
    require(type(a) is type(b) is Measurement and (a.case, a.rule) == (b.case, b.rule), "EDITOR_PAIR")
    if a.hard_violation:
        return "HARD"
    if b.hard_violation or a.observation is None or b.observation is None:
        return "MISSING"
    left, right = a.observation, b.observation
    require(type(left) is type(right), "EDITOR_PAIR")
    if type(left) is Schedule:
        if left.certified_lower < right.certified_lower:
            return "BOUND_REGRESSION"
        if left.makespan < right.makespan:
            return "WIN"
        if left.makespan > right.makespan:
            return "LOSS"
        if left.certified_lower > right.certified_lower:
            return "BOUND_ONLY"
        return "TIE"
    require(left.alternatives == right.alternatives, "EDITOR_UNIVERSE")
    if not set(right.ambiguous) <= set(left.ambiguous) or not set(right.unexplained) <= set(left.unexplained):
        return "HARD"
    if left.surviving < right.surviving:
        return "WIN"
    if right.surviving < left.surviving:
        return "LOSS"
    return "TIE" if left.surviving == right.surviving else "INCOMPARABLE"


def block_win(outcomes):
    require(type(outcomes) is tuple and len(outcomes) == 40 and all(x in {
        "HARD", "MISSING", "WIN", "BOUND_REGRESSION", "LOSS", "BOUND_ONLY", "TIE", "INCOMPARABLE"
    } for x in outcomes), "EDITOR_BLOCK")
    return "HARD" not in outcomes and outcomes.count("WIN") > 20


def _paired(left, right):
    l, a = left
    r, b = right
    if a.hard_violation:
        return "HARD"
    if any(row["score"]["status"] != "MEASURED" or
           row["disposition"] != ("UNCHANGED" if row["arm"].endswith("/unchanged") else "RETAIN")
           for row in (l, r)):
        return "MISSING"
    order = relation(a, b)
    require(a.candidate != b.candidate or order in {"TIE", "MISSING"}, "EDITOR_IDENTICAL")
    return order


def _block(session, block, access, read):
    """Resolve original score bytes by content pin, never by a user-chosen arm list."""
    frame = session._f
    rows = session.revealed_block(block, access=access)
    family = frame.blocks[block].family
    expected = {(u.original, seed, arm) for u in frame.cases[block] for seed in SEEDS for arm in ARMS}
    cases, costs, elapsed, failures = {}, Counter(), Counter(), Counter()
    for row in rows:
        score = row["score"]
        m = read(score["result"])
        require(type(m) is Measurement and m.pin == score["result"] and m.token == score["token"]
                and m.case == row["case"] and m.candidate == row["candidate"]
                and m.rule == frame.scoring[family], "EDITOR_RESULT")
        expected_type = Schedule if family == "scheduling" else Archive
        require((type(m.observation) is expected_type if score["status"] == "MEASURED"
                 else m.observation is None), "EDITOR_OUTCOME")
        dependencies = {m.audit, m.pin, m.rule, m.candidate, m.case}
        if type(m.observation) is Archive:
            dependencies.update(proof for _, proof in m.observation.exclusions)
        if type(m.observation) is Schedule:
            dependencies.add(m.observation.certificate)
        require(dependencies.isdisjoint(access.trust.withdrawn | access.trust.advisories), "EDITOR_REVOKED")
        key = row["case"], row["seed"], row["arm"]
        require(key in expected, "EDITOR_DUPLICATE")
        expected.remove(key)
        cases[key] = row, m
        costs[row["arm"]] += m.credits
        elapsed[row["arm"]] += m.elapsed_ms
        failures[(row["arm"], score["status"], row["disposition"])] += 1
    require(not expected, "EDITOR_ROSTER")
    results = {}
    for mode in INTERFACES:
        for g in (1, 2):
            for label, (a, b) in contrasts(g).items():
                pairs = tuple(_paired(cases[u.original, seed, mode + "/" + a],
                                      cases[u.original, seed, mode + "/" + b])
                              for u in frame.cases[block] for seed in SEEDS)
                results[mode, g, label] = (block_win(pairs), Counter(pairs))
    return results, costs, elapsed, failures


def _disposition(common, generation, limits):
    def passes(g, label):
        return common[f"{g}/{label}"]["passes"]

    editor = all(generation) and limits and all(passes(g, label) for g in (1, 2)
                                               for label in ("successive", "unchanged"))
    guidance = editor and all(passes(g, label) for g in (1, 2)
                              for label in ("direction", "total", "permutation"))
    return {"editor_improvement": editor, "guidance": guidance,
            "veto": [passes(g, "veto") and limits for g in (1, 2)]}


def eligible_frame(registration, design, n):
    return (registration.independent_draws and n == design["blocks_per_family"]
            and design["projected_credits"] <= registration.maximum_credits)


def assess(session, frozen, registration, *, access, read):
    """Consume all opened blocks once per report. No interim inference or dropping failures."""
    require(type(session) is BlindStudy and type(frozen) is FrozenEditors
            and type(registration) is Registration and callable(read), "EDITOR_INPUT")
    frame = session._f
    design = registration.record()
    require(frame._registration["sampling"] == identity(design), "EDITOR_DESIGN_CHANGED")
    with session._lock:
        session._guard(access, "OPEN", audit=True)
        for proof, body, who, purpose, earliest in session._proofs:
            _proof(frame, access, proof, body, who, purpose, earliest)
        require(session._editors == dict(frozen.identities(), unchanged=None)
                and session._proofs[1][1]["development"] == frozen.history, "EDITOR_NOT_FROZEN")
    identities = frozen.identities()
    transitions = (identities["E0"] != identities["C.1"], identities["C.1"] != identities["C.2"])
    by_family, all_credits = {}, 0
    for family in FAMILIES:
        groups = [b for b, target in frame.blocks.items() if target.family == family]
        n = len(groups)
        eligible = eligible_frame(registration, design, n)
        wins, pairs, costs, elapsed, outcomes = Counter(), {}, Counter(), Counter(), Counter()
        blocks = []
        for block in sorted(groups):
            data, credits, times, failures = _block(session, block, access, read)
            costs.update(credits)
            elapsed.update(times)
            outcomes.update(failures)
            for key, (won, counts) in data.items():
                wins[key] += int(won)
                pairs.setdefault(key, Counter()).update(counts)
            blocks.append({"block": block, "rows": [
                {"interface": m, "generation": g, "contrast": label, "win": won, "counts": dict(counts)}
                for (m, g, label), (won, counts) in data.items()]})
        all_credits += sum(costs.values())
        tables = {m: {} for m in INTERFACES}
        for (mode, g, label), counts in pairs.items():
            k = wins[mode, g, label]
            formal = eligible and mode == "common" and label in CONTRASTS
            bound = lower_bound(n, k) if formal else None
            harms = sum(counts[s] for s in ("LOSS", "BOUND_REGRESSION", "INCOMPARABLE"))
            tables[mode][f"{g}/{label}"] = {
                "wins": k, "blocks": n, "paired": dict(counts), "coverage": 40 * n - counts["MISSING"],
                "bound": bound, "harms": harms, "passes": bool(bound and bound["exceeds"]
                    and not counts["HARD"] and harms <= registration.maximum_loss_count)}
        by_family[family] = {"eligible": eligible, "sample": n, "blocks": blocks,
                             "credits": dict(costs), "elapsed_ms": dict(elapsed),
                             "outcomes": [{"arm": a, "status": s, "edit": d, "count": v}
                                          for (a, s, d), v in sorted(outcomes.items())], **tables}
    costs_ok = all_credits <= registration.maximum_credits
    for family, table in by_family.items():
        table["decision"] = _disposition(table["common"], transitions, costs_ok)
        table["descriptive_native_majority_only"] = [k for k, r in table["native"].items()
                                           if 2 * r["wins"] > r["blocks"]
                                           and 2 * table["common"][k]["wins"] <= r["blocks"]]
    session._guard(access, "OPEN", audit=True)
    return {"format": "scicert-editor-inference/1", "registration": frame.seal, "precision": design,
            "opened_head": session.head, "versions": identities, "lineage": frozen.history,
            "retained_transitions": list(transitions), "total_credits": all_credits, "costs_ok": costs_ok,
            "families": by_family, "across_families": {
                key: all(t["decision"][key] for t in by_family.values())
                for key in ("editor_improvement", "guidance")},
            "solver_gain": None, "training_authorized": False, "promotion_authorized": False}
