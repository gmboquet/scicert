"""Calibrate a shared fossil assemblage response from pre-preservation reference opportunities."""
from fractions import Fraction
from functools import lru_cache

from ..core.errors import require
from ..numerics.rational import format_q
from . import chronology_proxy as proxy, joint_chronology as dates
from .error_law_calibration import _lower_mass

ASSAY = "scicert-joint-fossil-assemblage-assay/1"
PLAN = "scicert-joint-fossil-reference-plan/1"
REGISTER = "scicert-joint-fossil-reference-register/1"
STREAM = "scicert-joint-fossil-assay-acquisition/1"
ROLES = {"reference":("true_taxa",), "taphonomy":("preserved","recovered"), "classification":("calls",)}
CALLS = ("positive","negative","unreported")


def mask(values, taxa):
    require(type(values) is list and all(type(v) is str and v in taxa for v in values) and
            len(values) == len(set(values)), "ASSEMBLAGE_TAXA")
    return sum(1 << taxa.index(v) for v in values)


def labels(value, taxa):
    return [name for i,name in enumerate(taxa) if value & (1 << i)]


def calls(values, taxa, *, coarsened):
    permitted = (*CALLS,"unknown") if coarsened else CALLS
    require(type(values) is dict and set(values) == set(taxa) and all(v in permitted for v in values.values()),
            "ASSEMBLAGE_CALLS")
    return tuple(values[name] for name in taxa)


def matches(actual, observed):
    return all(y == "unknown" or x == y for x,y in zip(actual,observed,strict=True))


def law(document, original):
    proxy._fields(document, ("format","taxa","regime","reference_stage","opportunity","methods","endmembers","assemblages"))
    require(document["format"] == ASSAY and document["reference_stage"] == "before-transport-and-preservation",
            "ASSEMBLAGE_ASSAY")
    taxa = tuple(dates._id(v) for v in dates._rows(document["taxa"],8,2))
    require(len(set(taxa)) == len(taxa), "ASSEMBLAGE_TAXA")
    dates._id(document["regime"])
    names = dates._rows(document["endmembers"],2,2)
    require(len({dates._id(n) for n in names}) == 2, "ASSEMBLAGE_ENDMEMBERS")
    proxy._fields(document["methods"], ROLES)
    method_ids = {proxy._digest_ref(key) for key in (document["opportunity"], *document["methods"].values())}
    require(len(method_ids) == 4, "ASSEMBLAGE_ASSAY_METHOD")
    for key in method_ids:
        original(key)
    rows = {}
    for row in dates._rows(document["assemblages"],64):
        proxy._fields(row, ("true_taxa","paths"))
        truth = mask(row["true_taxa"],taxa)
        require(truth not in rows, "ASSEMBLAGE_TRUTH_INVENTORY")
        paths = {}
        for record in dates._rows(row["paths"],64):
            proxy._fields(record, ("preserved","recovered","calls","weights"))
            preserved, recovered = (mask(record[k],taxa) for k in ("preserved","recovered"))
            path = preserved,recovered,calls(record["calls"],taxa,coarsened=False)
            pair = tuple(proxy._prob(v) for v in dates._rows(record["weights"],2,2))
            require(not preserved & ~truth and not recovered & ~preserved and path not in paths and any(pair),
                    "ASSEMBLAGE_TAPHONOMIC_PATH")
            paths[path] = pair
        require(all(sum(p[k] for p in paths.values()) == 1 for k in (0,1)), "ASSEMBLAGE_LAW_MASS")
        rows[truth] = paths
    require(0 in rows and all(any(t & (1 << i) for t in rows) for i in range(len(taxa))), "ASSEMBLAGE_TRUTH_INVENTORY")
    return taxa, rows


def _stream(doc, pin, role, assay, taxa, roster):
    proxy._fields(doc, ("format","role","assay","acquisition","method","trials","upstream"))
    require(doc["format"] == STREAM and doc["role"] == role and doc["assay"] == pin and
            doc["method"] == assay["methods"][role], "ASSEMBLAGE_CALIBRATION_STREAM")
    dates._id(doc["acquisition"])
    measured = {}
    for row in dates._rows(doc["trials"],1024,len(roster)):
        proxy._fields(row, ("trial","family","opportunities",*ROLES[role]))
        name = dates._id(row["trial"])
        require(name in roster and name not in measured and row["family"] == roster[name]["family"] and
                type(row["opportunities"]) is int and row["opportunities"] == 1, "ASSEMBLAGE_REFERENCE_UNIT")
        if role == "classification":
            measured[name] = calls(row["calls"],taxa,coarsened=True)
        else:
            values = tuple(None if row[k] is None else mask(row[k],taxa) for k in ROLES[role])
            measured[name] = values[0] if role == "reference" else values
    return measured


def _events(paths, taxa):
    # All groups are fixed by the registered assay before the calibration
    # readings arrive. Partial records can determine a group without identifying a whole path.
    events = {frozenset([path]) for path in paths}
    for k in (0,1,2):
        for value in {path[k] for path in paths}:
            events.add(frozenset(path for path in paths if path[k] == value))
    for i in range(len(taxa)):
        for k in (0,1):
            events.add(frozenset(path for path in paths if path[k] & (1 << i)))
        for value in CALLS:
            events.add(frozenset(path for path in paths if path[2][i] == value))
    return sorted((g for g in events if 0 < len(g) < len(paths)), key=lambda g:tuple(sorted(g)))


def _intersect(span, ends, lower, upper):
    p0,p1 = ends
    if p0 == p1:
        return span if lower <= p0 <= upper else None
    lo,hi = sorted(((lower-p0)/(p1-p0),(upper-p0)/(p1-p0)))
    a,b = max(span[0],lo),min(span[1],hi)
    return (a,b) if a <= b else None


def calibrate(q, assay, taxa, kernel, original, doc, protected, families):
    plan, reg = doc(q["calibration_plan"]), doc(q["calibration_register"])
    proxy._fields(plan, ("format","assay","regime","risk","dyadic_bits","refinement_depth","trials"))
    proxy._fields(reg, ("format","calibration_plan","streams"))
    require(plan["format"] == PLAN and type(plan["refinement_depth"]) is int and
            all(plan[k] == q[k] for k in ("assay","regime","risk","refinement_depth")) and
            reg["format"] == REGISTER and reg["calibration_plan"] == q["calibration_plan"], "ASSEMBLAGE_CALIBRATION_BINDING")
    proxy._fields(reg["streams"], ROLES)
    bits = plan["dyadic_bits"]
    require(type(bits) is int and 1 <= bits <= 32, "ASSEMBLAGE_CALIBRATION_PRECISION")
    occupied = set(protected) | {q["calibration_plan"],q["calibration_register"]}
    family_ids = set(families)
    roster = {}
    for row in dates._rows(plan["trials"],1024):
        proxy._fields(row, ("trial","family","genealogy","kind"))
        trial, family = dates._id(row["trial"]),dates._id(row["family"])
        proxy._digest_ref(row["genealogy"])
        require(trial not in roster and family not in family_ids and row["kind"] in ("reference","process-blank") and
                row["genealogy"] not in occupied, "ASSEMBLAGE_REFERENCE_REUSE")
        original(row["genealogy"])
        occupied.add(row["genealogy"])
        family_ids.add(family)
        roster[trial] = row
    readings, instruments = {},set()
    for role, key in reg["streams"].items():
        stream = doc(key)
        readings[role] = _stream(stream,q["assay"],role,assay,taxa,roster)
        upstream = dates._rows(stream["upstream"],64)
        for parent in upstream:
            proxy._digest_ref(parent)
        require(stream["acquisition"] not in instruments and len(set(upstream) | {key}) == len(upstream)+1 and
                occupied.isdisjoint([key,*upstream]), "ASSEMBLAGE_REFERENCE_REUSE")
        instruments.add(stream["acquisition"])
        for parent in upstream:
            original(parent)
        occupied.update([key,*upstream])
    groups = {t:_events(paths,taxa) for t,paths in kernel.items()}
    per = proxy._prob(q["risk"]) / max(1,2*sum(map(len,groups.values())))
    @lru_cache(maxsize=4096)
    def lower(n,k):
        return _lower_mass(n,k,per,bits)
    candidates = {t:[] for t in kernel}
    blanks, unverified_blanks, incompatible = [],[],[]
    work = 0
    for trial,row in roster.items():
        truth = readings["reference"][trial]
        kept,found = readings["taphonomy"][trial]
        observed = readings["classification"][trial]
        if row["kind"] == "process-blank":
            require(truth is None or truth == 0, "ASSEMBLAGE_PROCESS_BLANK")
            (blanks if truth == 0 else unverified_blanks).append(trial)
        require(truth is None or truth in kernel, "ASSEMBLAGE_UNKNOWN_REFERENCE")
        require((kept is None or found is None or not found & ~kept) and
                (truth is None or all(v is None or not v & ~truth for v in (kept,found))), "ASSEMBLAGE_TAPHONOMIC_PATH")
        admissible = False
        for t in (kernel if truth is None else [truth]):
            work += len(kernel[t])
            require(work <= 4_000_000, "RESOURCE_LIMIT")
            choices = {path for path in kernel[t] if (kept is None or path[0] == kept) and
                       (found is None or path[1] == found) and matches(path[2],observed)}
            admissible |= bool(choices)
            # For a missing reference, count a possible opportunity in every
            # truth denominator but claim no definite hit or exclusion.
            candidates[t].append(choices if truth is not None else None)
        if not admissible:
            incompatible.append(trial)
    require(blanks and any(v is not None and v != 0 for v in readings["reference"].values()), "ASSEMBLAGE_REFERENCE_AND_BLANK_REQUIRED")
    span = None if incompatible else (Fraction(),Fraction(1))
    active = {}
    for t,events in sorted(groups.items()):
        for group in events:
            n = len(candidates[t])
            work += n
            require(work <= 4_000_000,"RESOURCE_LIMIT")
            if span is None:
                break
            positive = sum(1 for s in candidates[t] if s and s <= group)
            negative = sum(1 for s in candidates[t] if s and s.isdisjoint(group))
            ends = [sum(kernel[t][path][k] for path in group) for k in (0,1)]
            observed = lower(n,positive),1-lower(n,negative)
            narrowed = _intersect(span,ends,*observed)
            if narrowed != span:
                constraint = {"true_taxa":labels(t,taxa),"group":[{"preserved":labels(p,taxa),"recovered":labels(r,taxa),
                              "calls":dict(zip(taxa,c,strict=True))} for p,r,c in sorted(group)],
                              "possible_opportunities":n,"certain_hits":positive,"certain_exclusions":negative,
                              "endmember_probability":dates._wire(ends),"calibration_interval":dates._wire(observed)}
                if narrowed is None:
                    active["conflict"] = constraint
                else:
                    for i,side in enumerate(("lower","upper")):
                        if narrowed[i] != span[i]:
                            active[side] = constraint
            span = narrowed
    return span, {"joint_mixture_interval":None if span is None else dates._wire(span),"risk":q["risk"],
                  "per_one_sided_bound_risk":format_q(per),"dyadic_bits":bits,"registered_opportunities":len(roster),
                  "known_process_blanks":sorted(blanks),"process_blanks_without_reference":sorted(unverified_blanks),
                  "active_constraints":active,"missing_references":sorted(k for k,v in readings["reference"].items() if v is None),
                  "paths_outside_adopted_response_family":sorted(incompatible),
                  "constraints":sum(map(len,groups.values())),"truth_denominators":[{"true_taxa":labels(t,taxa),
                      "possible_reference_opportunities":len(candidates[t])} for t in sorted(kernel)]}


def realization(taxa, kernel, theta):
    return [{"true_taxa":labels(truth,taxa),"paths":[{"preserved":labels(p,taxa),"recovered":labels(r,taxa),
             "calls":dict(zip(taxa,c,strict=True)),"probability":format_q(a + (b-a)*theta)}
             for (p,r,c),(a,b) in sorted(paths.items())]} for truth,paths in sorted(kernel.items())]


def projected_response(taxa, kernel, span):
    """End-to-end classification and joint recovery intervals under one common mixture."""
    if span is None:
        return None
    rows = []
    for truth,paths in sorted(kernel.items()):
        by_call, by_recovery = {},{}
        for (_,recovered,calls_),pair in paths.items():
            for table, key in ((by_call,calls_),(by_recovery,recovered)):
                row = table.setdefault(key,[Fraction(),Fraction()])
                for i in (0,1):
                    row[i] += pair[i]
        def interval(ends):
            a,b = ends
            return dates._wire(sorted(a+(b-a)*t for t in span))
        rows.append({"true_taxa":labels(truth,taxa),
                     "reported_classifications":[{"calls":dict(zip(taxa,c,strict=True)),"probability_outer":interval(p)}
                                                 for c,p in sorted(by_call.items())],
                     "recovered_assemblages":[{"recovered":labels(r,taxa),"probability_outer":interval(p)}
                                              for r,p in sorted(by_recovery.items())]})
    return rows
