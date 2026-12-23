"""Independent desk only. There is deliberately no author route to this module."""
from fractions import Fraction
from statistics import median

from .author_effort import METHODS, freeze, pinned
from .author_inventory import require
from .compiler import digest

FIELDS = {"assumption": {"location", "scope"},
          "failure": {"path", "location", "actual", "expected", "premise"},
          "routine": {"automatic_record"}}
OPEN, FAIL, MET = "unassessable", "failed", "met"


def coverage(inventory, findings):
    """Anonymous adjudicated links. A wrong or absent link is a miss, never a new denominator."""
    require(set(inventory) == set(FIELDS) == set(findings), "unregistered review category")
    result = {}
    for category, needed in FIELDS.items():
        roster, answers = inventory[category], findings[category]
        require(type(roster) is list and all(pinned(item) for item in roster)
                and len(set(roster)) == len(roster) and set(answers) <= set(roster),
                "unexpected or repeated independent item")
        hits = 0
        for item in roster:
            if item in answers:
                row = answers[item]
                require(set(row) == needed | {"adjudication", "correct"}
                        and all(pinned(row[k]) for k in needed | {"adjudication"})
                        and type(row["correct"]) is bool, "invalid adjudicated link")
                hits += int(row["correct"])
        result[category] = {"hits": hits, "total": len(roster),
                            "status": OPEN if not roster else MET if hits == len(roster) else FAIL}
    return result


def combined(results):
    return FAIL if FAIL in results else MET if results and all(v == MET for v in results) else OPEN


def compare(plan, *, adopted, inventory, attempts, decisions):
    """Only call with authenticated originals for the pair and its independent reviewers.

    decisions maps each available arm to a review of that exact submission.
    An absent row is distinct from an observed unsuccessful attempt.
    """
    require(freeze(plan) == adopted and digest(inventory) == plan["denominators"]
            and set(attempts) <= set(METHODS) and set(decisions) <= set(attempts),
            "design, inventory or arm substitution")
    states, reasons, counts = {}, {}, {}
    for key in METHODS:
        a, d = attempts.get(key), decisions.get(key)
        states[key] = OPEN
        reasons[key] = []
        if a is None:
            reasons[key].append("absent")
            continue
        require(a["method"] == key and a["pair"] == adopted and a["format"] == "author-attempt/1",
                "wrong attempt scope")
        failed = a["outcome"] != "submitted" or bool(a["blocks"])
        reasons[key].extend([*a["blocks"], *a["gaps"]])
        if a["outcome"] != "submitted":
            reasons[key].append(a["outcome"])
        if d is not None:
            require(d["attempt"] == digest(a) and d["authority"] == plan["review"]
                    and pinned(d["review_receipt"])
                    and all(type(d[k]) is bool for k in ("equivalent", "complete", "observed")),
                    "unbound comparison or reviewer")
            for k in ("equivalent", "complete", "observed"):
                if not d[k]:
                    reasons[key].append(k + "_missing")
            failed |= not d["complete"] or not d["equivalent"]
            if key == "scicert":
                counts = coverage(inventory, d["links"])
            if d["observed"] and not a["gaps"]:
                states[key] = MET
        else:
            reasons[key].append("unreviewed")
        if failed:
            states[key] = FAIL if key == "scicert" else OPEN
    status = combined(list(states.values()))
    reductions = {}
    metrics = ["tokens"] if plan["stage"] == "study" else ["active_ns"]
    if plan["stage"] == "change" and plan["role"] != "person":
        metrics.append("cost")
    for metric in metrics:
        def raw(method):
            if method in attempts:
                a = attempts[method]
                return a["code"][metric] if metric == "tokens" else a[metric]
        base, sci = map(raw, METHODS)
        good = status == MET and base and base > 0 and sci is not None and sci >= 0
        r = Fraction(base - sci, base) if good else None
        reductions[metric] = {"baseline": base, "scicert": sci,
                              "reduction": str(r) if good else None,
                              "status": (FAIL if status == FAIL else OPEN if not good
                                         else FAIL if metric == "tokens" and r < Fraction(9, 10)
                                         else MET if metric == "tokens" else "paired")}
    return {"pair": adopted, **{k: plan[k] for k in ("id", "family", "role", "stage", "variant")},
            "arms": states, "reasons": reasons, "inventory": counts, "metrics": reductions,
            "attempts": {k: digest(a) for k, a in attempts.items()},
            "reviews": {k: d["review_receipt"] for k, d in decisions.items()},
            "eligibility": combined([status, *[counts[k]["status"] if k in counts else OPEN for k in FIELDS]])}


def report(designs, results, *, roster_pin):
    """One row per planned cohort, including wholly absent cohorts. No pooled benefit."""
    registered = {p["id"]: freeze(p) for p in designs}
    require(registered and len(registered) == len(designs) and digest(registered) == roster_pin
            and set(results) <= set(registered), "use the entire adopted roster once")
    groups = {}
    for p in designs:
        row = results.get(p["id"])
        fields = ("family", "role", "variant", "stage")
        require(row is None or row["pair"] == registered[p["id"]] and row["id"] == p["id"]
                and all(row[k] == p[k] for k in fields), "mispaired result")
        groups.setdefault(tuple(p[k] for k in fields), []).append(row)
    summaries = []
    for (family, role, variant, stage), rows in sorted(groups.items()):
        metrics = ["tokens"] if stage == "study" else ["active_ns"]
        if stage == "change" and role != "person":
            metrics.append("cost")
        panel = {}
        for k in metrics:
            pairs = [row["metrics"][k] for row in rows if row is not None]
            values = sorted(Fraction(z["reduction"]) for z in pairs if z["reduction"] is not None)
            limit = Fraction(9, 10) if k == "tokens" else Fraction(4, 5)
            target = min(values) if values and k == "tokens" else median(values) if values else None
            incomplete = len(values) != len(rows)
            failed = any(z["status"] == FAIL for z in pairs)
            state = FAIL if failed else OPEN if incomplete else MET if target >= limit else FAIL
            panel[k] = {"status": state, "paired": len(values), "reductions": list(map(str, values)),
                        "median": str(median(values)) if values else None,
                        "observed_range": [str(values[0]), str(values[-1])] if values else [],
                        "leave_one_out_medians": [str(median(values[:i] + values[i+1:]))
                                                   for i in range(len(values))] if len(values) > 1 else []}
        eligible = combined([r["eligibility"] if r else OPEN for r in rows])
        summaries.append({"family": family, "role": role, "stage": stage, "variant": variant,
                          "expected": len(rows), "missing": rows.count(None), "panel": panel,
                          "status": combined([eligible, *[x["status"] for x in panel.values()]])})
    return {"format": "author-cohorts/1", "roster": roster_pin, "cohorts": summaries,
            "scope": "observed dispersion and deletion sensitivity only, no population or release claim"}
