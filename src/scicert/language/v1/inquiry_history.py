"""Import exposed, paid inquiry journals without executing the historical host.

Only the roster and receipts are checked here. Selection, physical checks
and comparison to the logged decisions belong to the receiving source.
"""
from __future__ import annotations

from hashlib import sha256
import re

from . import compiler
from .ast import LanguageError
from .exact_wire import format_rational, parse_rational
from .inquiry_programs import InquiryPrograms

FORMAT = "scicert-inquiry-history/1"
MAX_PLAN = 32768
SLOTS = frozenset(("setup", "start", "positions", "policies", "learning", "closure",
                   "access", "proposals", "review", "machines", "editor", "solver"))


def pin(raw):
    return "sha256:" + sha256(raw).hexdigest()


def require(ok, why):
    if not ok:
        raise LanguageError("INQUIRY_HISTORY", why)


def keys(obj, names):
    require(type(obj) is dict and set(obj) == set(names.split()), "unexpected journal fields")


def same(x, y, why):
    # Python equality alone conflates Booleans with the integers 0 and 1.
    require(compiler.canonical(x) == compiler.canonical(y), why)


def integer(x, lower=0, upper=(1 << 63) - 1):
    require(type(x) is int and lower <= x <= upper, "invalid journal integer")
    return x


def name(x):
    require(type(x) is str and 0 < len(x) <= 200 and x.strip() == x, "invalid identifier")
    return x


def number(x):
    require(type(x) is str and len(x) <= 256, "expected an exact fraction string")
    raw = x if "/" in x else x + "/1"
    q = parse_rational(raw)
    require(str(q) == x, "use canonical fraction text in the original reading")
    return dict(kind="number", value=format_rational(q))


def record(tag, **fields):
    return dict(kind="record", type=tag, fields=fields)


def select_history(raw, expected):
    require(type(raw) is bytes and len(raw) <= MAX_PLAN and pin(raw) == expected,
            "select the original inquiry plan independently")
    plan = compiler.decode_json(raw)
    keys(plan, "format scope sources offers generations profiles positions clock_radius")
    require(plan["format"] == FORMAT and plan["scope"] == "exposed-learning-only",
            "only exposed learning journals are permitted")
    docs = plan["sources"]
    require(type(docs) is dict and set(docs) == SLOTS and all(
        type(v) is str and re.fullmatch(r"sha256:[a-f0-9]{64}", v) for v in docs.values())
        and len(set(docs.values())) == len(docs), "give distinct original identities for all roles")
    integer(plan["profiles"], 1, 256)
    integer(plan["positions"], 4, 128)
    integer(plan["clock_radius"], 0, 86400)
    integer(plan["generations"], 1, 8)
    integer(plan["offers"], 1, 64)
    return plan


def _lines(raw, cap):
    require(raw.endswith(b"\n") and b"\r" not in raw and raw.count(b"\n") <= cap,
            "require an LF-terminated journal within its enrollment limit")
    rows = []
    for i, line in enumerate(raw.split(b"\n")[:-1], 1):
        require(0 < len(line) <= 524288, "empty or oversized journal entry")
        value = compiler.decode_json(line)
        require(type(value) is dict, "expected one object per journal line")
        rows.append((value, dict(line=i, sha256=pin(line + b"\n"))))
    return rows


def _roster(doc, plan):
    keys(doc, "rows missing")
    rows = doc["rows"]
    require(type(rows) is list and len(rows) == plan["profiles"] and type(doc["missing"]) is dict,
            "wrong profile count")
    seen = set(doc["missing"])
    for row in rows:
        keys(row, "key x h ids")
        k = name(row["key"])
        require(k not in seen and row["h"] == str(plan["clock_radius"]), "duplicate day or wrong clock")
        seen.add(k)
        ids, coords = row["ids"], row["x"]
        require(type(ids) is list and type(coords) is list and
                len(ids) == len(coords) == plan["positions"] == len(set(map(name, ids))),
                "invalid position inventory")
        for x in coords:
            number(x)
    return rows


def _day(item, roster, budget):
    keys(item, "key readings verdict direction oriented_pairs checks")
    require(item["key"] == roster["key"], "changed profile or enrollment order")
    rows = item["readings"]
    require(type(rows) is list and 1 <= len(rows) <= budget, "empty or over-budget purchases")
    used, values = set(), []
    for box in rows:
        require(type(box) is list and len(box) == 5, "expected a complete paid reading")
        i = integer(box[0], 0, len(roster["ids"]) - 1)
        require(i not in used and box[1] == roster["ids"][i] and box[2] == roster["x"][i],
                "duplicate purchase or changed source row or coordinate")
        used.add(i)
        values.append(record("Reading", index=i, row_id=box[1], coordinate=number(box[2]),
                             lower=number(box[3]), upper=number(box[4])))
    require(item["verdict"] in ("excluded", "unresolved"), "incomplete acquisition")
    return record("InquiryDay", key=item["key"], readings=values, verdict=item["verdict"],
                  direction=integer(item["direction"], -1, 1), pairs=integer(item["oriented_pairs"]))


def _score(x, profiles, budget):
    keys(x, "early exclusions invalid openings oriented_pairs panels reserved")
    require(integer(x["panels"]) == profiles and integer(x["invalid"]) == 0
            and integer(x["reserved"]) == profiles * budget, "incomplete or resized summary")
    return record("HistoricalScore", detections=integer(x["exclusions"]), early=integer(x["early"]),
                  reserved=x["reserved"], reads=integer(x["openings"]), pairs=integer(x["oriented_pairs"]))


def _layout(plan, setup, docs, learning):
    arms = setup["arms"]
    require(type(arms) is list and 1 <= len(arms) <= 8 and "fixed" not in arms and
            len(set(map(name, arms))) == len(arms), "invalid procedure enrollment")
    g, n = plan["generations"], plan["offers"]
    require(g * n * len(arms) <= 1024, "oversized offer roster")
    proposals = [[a, j, i] for a in arms for j in range(1, g+1) for i in range(n)]
    paid = [[a, j, i] for a in arms for j in range(1, g+1) for i in ["parent", *range(n)]]
    # The fixed optimizer also bought readings. It did not issue self-edits.
    extra = [["fixed", "parent"]] + [["fixed", j, i] for j in range(1, g+1) for i in range(n)]
    actual = {}
    for key, labels in (("access", paid + extra), ("review", proposals),
                        ("proposals", [tag for x in proposals for tag in (x, x+["probe"])])):
        require(learning[key] == pin(docs[key]), "selection manifest names another journal")
        raw = _lines(docs[key], len(labels))
        require(len(raw) == len(labels), "incomplete journal")
        indexed = {}
        for tag, (item, origin) in zip(labels, raw):
            label = [item["arm"], item["g"], item["n"]] if key == "review" else item["label"]
            same(label, tag, "journal order, label or role changed")
            if key != "review":
                integer(item["cpu_ns"])
            indexed[tuple(tag)] = item, origin
        actual[key] = indexed
    require(learning["machines"] == pin(docs["machines"]), "unbound solver table")
    return actual


def _machine_table(docs, runs, programs):
    tables = {}
    for row, origin in _lines(docs["machines"], len(runs)):
        code = integer(row["plan"], 1)
        require(code not in tables, "duplicate solver table")
        programs.machine(row)
        tables[code] = row, origin
    ordered = {}
    for item, _ in runs.values():
        keys(item, "label plan solver summary cpu_ns records")
        code = integer(item["plan"], 1)
        require(code in tables and item["solver"] == tables[code][0]["solver"],
                "access uses an unregistered solver")
        ordered[code] = None
    require(list(ordered) == list(tables), "solver cache must match first-use order")
    return tables


def _enroll(arm, plan, learning, setup, rows, books, machines, programs):
    seq = learning["ancestry"][arm]
    require(type(seq) is list and len(seq) == plan["generations"] + 1, "incomplete editor lineage")
    keys(seq[0], "editor code")
    entries, links = [], []
    count, budget = len(rows), setup["budget"]
    for g in range(1, len(seq)):
        parent, step = seq[g-1], seq[g]
        keys(step, "before after hints parent code editor slot")
        old, new = integer(parent["code"], 1), integer(step["code"], 1)
        require(parent["editor"] == step["parent"] == programs.editor(old)
                and step["editor"] == programs.editor(new), "retained editor bytes changed")
        winner = -1 if step["slot"] is None else integer(step["slot"], 0, plan["offers"]-1)
        votes = step["hints"]
        require(type(votes) is list and 0 < len(votes) <= plan["offers"], "malformed feedback")
        for h in votes:
            integer(h, -1, 1)
        final = _score(step["after"], count, budget)
        for i in range(-1, plan["offers"]):
            label = [arm, g, "parent" if i < 0 else i]
            item, where = books["access"][tuple(label)]
            table, machine = machines[item["plan"]]
            require(type(item["records"]) is list and len(item["records"]) == count,
                    "missing or extra learning days")
            days = [_day(x, y, budget) for x, y in zip(item["records"], rows)]
            code = item["plan"]
            entry = dict(account=where["sha256"], arm=arm, generation=g, slot=i, plan=code,
                         days=days, clock_radius=plan["clock_radius"], choices=table["choices"],
                         parent=old, votes=votes, retained=new,
                         winner=winner, final_score=final, score=_score(item["summary"], count, budget))
            link = dict(label=label, access=where, solver=item["solver"], machine=machine,
                        parent=parent["editor"], retained=step["editor"], access_cpu_ns=item["cpu_ns"],
                        machine_cpu_ns=table["cpu_ns"])
            if i == -1:
                require(code == old, "parent account used another plan")
                same(item["summary"], step["before"], "parent totals differ")
                entry.update(ordinary=0, hint=0, editor_slot=-1, losses=[], admissible=True, improved=False)
            else:
                review, screen = books["review"][tuple(label)]
                keys(review, "arm g n child code summary losses admissible beats_incumbent")
                require(integer(review["code"]) == code and review["child"] == programs.editor(code),
                        "review uses a different child")
                same(review["summary"], item["summary"], "access and review totals differ")
                losses = review["losses"]
                require(type(losses) is list and len(losses) <= count and
                        len(set(map(name, losses))) == len(losses) and
                        type(review["admissible"]) is bool and type(review["beats_incumbent"]) is bool,
                        "invalid review decisions")
                edit, edit_origin = books["proposals"][tuple(label)]
                probe, probe_origin = books["proposals"][tuple(label+["probe"])]
                programs.proposal(edit, label, old, code, False)
                programs.proposal(probe, label+["probe"], code, code, True)
                args = edit["inputs"]
                entry.update(ordinary=integer(args["ordinary"], 1), hint=integer(args["hint"], -1, 1),
                             editor_slot=integer(args["slot"]), losses=losses, admissible=review["admissible"],
                             improved=review["beats_incumbent"])
                link.update(child=review["child"], review=screen, edit=edit_origin, probe=probe_origin,
                            proposal=edit["attempt"], solver_probe=probe["attempt"],
                            edit_cpu_ns=edit["cpu_ns"], probe_cpu_ns=probe["cpu_ns"])
            if i == winner:
                require(code == new, "selected slot produced a different editor")
                same(item["summary"], step["after"], "selected account totals differ")
            entries.append(record("Journal", **entry))
            links.append(link)
    return entries, links


def bind_history(plan_raw, expected, docs, procedures):
    """Select one or two complete learning arms. Never load calibration or transfer."""
    plan = select_history(plan_raw, expected)
    require(type(docs) is dict and set(docs) == SLOTS and all(type(v) is bytes for v in docs.values())
            and sum(map(len, docs.values())) <= compiler.MAX_WIRE_BYTES, "wrong or oversized source set")
    require(all(pin(raw) == plan["sources"][key] for key, raw in docs.items()), "source identity changed")
    require(type(procedures) in (tuple, list) and 1 <= len(procedures) <= 2 and
            len(set(map(name, procedures))) == len(procedures), "select one or two distinct procedures")
    try:
        setup, start, positions, policies, learning, done = (
            compiler.decode_json(docs[key])
            for key in ("setup", "start", "positions", "policies", "learning", "closure"))
        same(start, dict(host=setup, stage="learn"), "wrong setup or phase")
        keys(done, "hash cpu_ns wall_ns")
        require(done["hash"] == pin(docs["learning"]), "missing original phase closure")
        integer(done["cpu_ns"])
        integer(done["wall_ns"])
        keys(learning, "ancestry fixed summary proposals access review machines")
        programs = InquiryPrograms(docs["editor"], docs["solver"], setup, policies)
        integer(setup["budget"], 4, 4)
        require(type(learning["ancestry"]) is dict and set(learning["ancestry"]) == set(setup["arms"])
                and set(procedures) <= set(setup["arms"]), "procedure has no learning history")
        require(1 <= len(setup["arms"]) <= 8, "invalid procedure count")
        rows = _roster(positions, plan)
        books = _layout(plan, setup, docs, learning)
        tables = _machine_table(docs, books["access"], programs)
        count = len(procedures) * plan["generations"] * (plan["offers"] + 1)
        require(count * len(rows) * setup["budget"] <= 32768, "oversized accounting window")
        entries, links = [], []
        for arm in procedures:
            part, ancestry = _enroll(arm, plan, learning, setup, rows, books, tables, programs)
            entries.extend(part)
            links.extend(ancestry)
        require(len({x["access"]["sha256"] for x in links}) == len(entries), "reused access row")
        wire = compiler.canonical({"entries": entries})
        report = dict(format=FORMAT, declaration=expected, sources=plan["sources"],
                      procedures=list(procedures), accounts=links, clock_radius=plan["clock_radius"],
                      reserved_per_profile=setup["budget"], reconstructed_unit_price=1,
                      missing=positions["missing"], historical_core=setup["core"], inputs_sha256=pin(wire),
                      historical_execution_replayed=False, scientific_qualification=False,
                      authenticated=False, rsi_eligibility=False)
        report["identity"] = compiler.digest(report)
        return wire, report
    except LanguageError:
        raise
    except (KeyError, ValueError, TypeError, IndexError, AttributeError, OverflowError) as exc:
        raise LanguageError("INQUIRY_HISTORY", "malformed learning history") from exc


def project_history(plan, expected, docs, procedures, directory, expected_manifest=None):
    """Persist an unexecuted projection for independent comparison and pin selection."""
    wire, report = bind_history(plan, expected, docs, procedures)
    return _store_projection("inquiry-plan.json", plan, wire, report, directory, expected_manifest)


def _store_projection(filename, plan, wire, report, directory, expected_manifest):
    from .ordered_scan import _Archive
    store = _Archive(directory, expected_manifest)
    store.bind(filename, plan)
    store.bind("transformation.json", compiler.canonical(report))
    store.bind("inputs.json", wire)
    summary = dict(format=report["format"], outcome="PROJECTED", transformation=report["identity"],
                   inputs_sha256=pin(wire), entries=len(report["accounts"]),
                   authority=dict(execution_completed=False, input_authentication=False,
                                  scientific_qualification=False, rsi_eligibility=False))
    summary["identity"] = compiler.digest(summary)
    store.close(summary)
    return summary
