"""Lift certified forecast intervals to pairwise claims about future readings."""
from itertools import combinations

from scicert.core.errors import require
from scicert.core.lean_source import kernel_decision
from scicert.evidence import affine_feasibility_native, affine_projection_native, prospective_proxy
from scicert.numerics import closed_intervals
from . import joint_identification_native as joint


MODULE = "SciCert.UQ.ProxyDiscrimination"
METHODS = [MODULE + "." + name for name in ("separated_sound", "contains_iff", "contains_sound")]
NAMESPACE = "SciCertProspectiveProxy"
BINDING = "PROSPECTIVE_NATIVE_DISCRIMINATION"


def _proof(lines, audits, name, proposition):
    lines.append(f"theorem {name} : {proposition} := " + kernel_decision(proposition, BINDING))
    _audit(lines, audits, name)


def _audit(lines, audits, name):
    lines.append(f"#print axioms {name}")
    audits.append(f"{NAMESPACE}.{name}")


def _common_point(left, right, budget):
    i = j = 0
    while i < len(left) and j < len(right):
        budget.tick()
        a, b = left[i]
        c, d = right[j]
        if b < c:
            i += 1
        elif d < a:
            j += 1
        else:
            return max(a, c)
    require(False, BINDING, "The two published supports have no shared reading")


def _margin(lines, audits, i, j, exact_i, exact_j, value, budget):
    margin = closed_intervals.endpoint(value)
    require(margin > 0, BINDING)
    suffix = f"{i}With{j}"
    name = f"margin{suffix}"
    cert = f"separationCertificate{suffix}"
    lines.append(f"def {name} : ℚ := {affine_feasibility_native._rational(margin, budget)}")
    _proof(lines, audits, cert, f"{MODULE}.separated {name} issuedSet{i} issuedSet{j} = true")
    lhs = f"(issuedRange{i} x).mp hx" if exact_i else f"issuedRange{i} x hx"
    rhs = f"(issuedRange{j} y).mp hy" if exact_j else f"issuedRange{j} y hy"
    claim = f"physicalSeparation{suffix}"
    lines.extend([
        f"theorem {claim} : 0 < ({name} : ℝ) ∧ ∀ x y : ℝ,",
        f"    issuedPhysical{i} x → issuedPhysical{j} y → ({name} : ℝ) ≤ |x - y| := by",
        f"  obtain ⟨positive, bound⟩ := {MODULE}.separated_sound {cert}",
        f"  exact ⟨positive, fun x y hx hy => bound x y ({lhs}) ({rhs})⟩",
    ])
    _audit(lines, audits, claim)


def _overlap(lines, audits, i, j, exact, point, budget):
    suffix = f"{i}With{j}"
    name = f"sharedReading{suffix}"
    cert = f"sharedReadingCertificate{suffix}"
    lines.append(f"def {name} : ℚ := {affine_feasibility_native._rational(point, budget)}")
    _proof(lines, audits, cert, f"{MODULE}.contains {name} issuedSet{i} = true ∧ "
                                f"{MODULE}.contains {name} issuedSet{j} = true")
    real = f"({name} : ℝ)"
    cover_i = f"{MODULE}.contains_sound {cert}.1"
    cover_j = f"{MODULE}.contains_sound {cert}.2"
    if exact:
        claim = f"sharedAttainableReading{suffix}"
        statement = f"issuedPhysical{i} {real} ∧ issuedPhysical{j} {real}"
        proof = f"⟨(issuedRange{i} _).mpr ({cover_i}), (issuedRange{j} _).mpr ({cover_j})⟩"
    else:
        claim = f"sharedEnclosureReading{suffix}"
        covers = affine_projection_native.MODULE + ".covers"
        statement = f"{covers} {real} issuedSet{i} ∧ {covers} {real} issuedSet{j}"
        proof = f"⟨{cover_i}, {cover_j}⟩"
    lines.append(f"theorem {claim} : {statement} := {proof}")
    _audit(lines, audits, claim)


def render(lines, audits, laws, prediction, budget):
    worlds = prediction["worlds"]
    disc = prediction["discrimination"]
    require(list(laws) == sorted(worlds) and disc.keys() == {"pair_scope", "reading_units", "pairs"}
            and disc["pair_scope"] == "worlds-with-nonempty-original-fit-or-fit-enclosure"
            and disc["reading_units"] == "canonical-registered-instrument-output", BINDING)
    names = list(laws)
    indexes = {n: i for i, n in enumerate(names)}
    fitted = [n for n in names if worlds[n]["input_support"]]
    rows = disc["pairs"]
    require(type(rows) is list and len(rows) == len(fitted) * (len(fitted) - 1) // 2, BINDING)
    roster = joint._list(f"({joint._string(n)},issuedInputs{i})" for i, n in enumerate(names))
    published = []
    intervals = {n: closed_intervals.components(worlds[n]["reading_center_support"]) for n in fitted}
    for row, (a, b) in zip(rows, combinations(fitted, 2), strict=True):
        budget.tick()
        require(type(row) is dict and row.get("worlds") == [a, b], BINDING)
        published.append(f"({joint._string(a)},{joint._string(b)})")
        i, j = indexes[a], indexes[b]
        exact_i = worlds[a]["result_kind"] == prospective_proxy.EXACT
        exact_j = worlds[b]["result_kind"] == prospective_proxy.EXACT
        if row.get("status") == "disjoint":
            require(row.keys() == {"worlds", "status", "separation_margin_lower_bound"}, BINDING)
            _margin(lines, audits, i, j, exact_i, exact_j, row["separation_margin_lower_bound"], budget)
        else:
            exact = exact_i and exact_j
            status = "overlapping-attainable-readings" if exact else "unresolved-overlapping-enclosures"
            require(row.keys() == {"worlds", "status"} and row["status"] == status, BINDING)
            _overlap(lines, audits, i, j, exact, _common_point(intervals[a], intervals[b], budget), budget)
    _proof(lines, audits, "discriminationRoster",
           f"{MODULE}.requiredPairs {roster} = {joint._list(published)}")
