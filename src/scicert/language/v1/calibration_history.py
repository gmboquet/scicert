"""Project solver-only calibration receipts, with no learning or application observations.

The source owns acquisition semantics, ranking and reconciliation. Enrollment,
lineage and correspondence to the original solver requests are checked here.
"""
from __future__ import annotations

import re

from . import compiler
from .ast import LanguageError
from .inquiry_history import (MAX_PLAN, _day, _lines, _machine_table, _roster, _score,
                              integer, keys, name, pin, record, require, same, select_history,
                              _store_projection)
from .inquiry_programs import InquiryPrograms

FORMAT = "scicert-inquiry-calibration/1"
SLOTS = frozenset(("setup", "policies", "editor", "solver", "learning_plan", "learning",
                   "learning_closure", "start", "positions", "selection", "closure",
                   "access", "proposals", "machines"))


def select_calibration(raw, expected):
    require(type(raw) is bytes and len(raw) <= MAX_PLAN and pin(raw) == expected,
            "select the calibration plan independently")
    plan = compiler.decode_json(raw)
    keys(plan, "format scope sources profiles positions clock_radius control_arm")
    require(plan["format"] == FORMAT and plan["scope"] == "exposed-calibration-only",
            "only exposed calibration journals are permitted")
    sources = plan["sources"]
    require(type(sources) is dict and set(sources) == SLOTS and all(
        type(v) is str and re.fullmatch(r"sha256:[a-f0-9]{64}", v) for v in sources.values())
        and len(set(sources.values())) == len(sources), "provide distinct calibration originals")
    integer(plan["profiles"], 1, 256)
    integer(plan["positions"], 4, 128)
    integer(plan["clock_radius"], 0, 86400)
    name(plan["control_arm"])
    return plan


def _lineage(plan, prior, setup, learning, programs):
    """Recover the original roster. Enrollment order is independent of file key order."""
    arms, ancestry = setup["arms"], learning["ancestry"]
    require(1 <= len(arms) <= 8 and plan["control_arm"] in arms and
            type(ancestry) is dict and set(arms) == set(ancestry), "missing predecessor or control arm")
    require(set(arms).isdisjoint(("memory", "reset", "fixed")), "ambiguous control name")
    entrants = {}

    def enroll(key, method, memory, origin, index):
        require(name(key) not in entrants and key not in setup["controls"] and key != "fixed",
                "duplicate calibration role")
        entrants[key] = (method, memory, origin, index)

    for arm in sorted(arms):
        seq = ancestry[arm]
        require(type(seq) is list and len(seq) == prior["generations"]+1, "incomplete ancestry")
        for i, entry in enumerate(seq):
            code = integer(entry["code"], 1)
            require(entry["editor"] == programs.editor(code), "changed retained editor")
            if i == 0:
                keys(entry, "editor code")
                require(code == programs.initial, "wrong original editor")
            else:
                keys(entry, "before after hints parent code editor slot")
                require(entry["parent"] == seq[i-1]["editor"], "wrong preceding editor")
                if entry["slot"] is None:
                    require(entry["editor"] == entry["parent"], "unissued change of method")
                else:
                    integer(entry["slot"], 0, prior["offers"]-1)
            enroll(arm+str(i), code, 0, arm, i)
            if arm == plan["control_arm"]:
                enroll("memory"+str(i), programs.initial, code, arm, i)
                enroll("reset"+str(i), programs.initial, 0, arm, i)
    require("fixed" not in setup["controls"], "ambiguous fixed assignment")
    enroll("fixed4", programs.initial, integer(learning["fixed"], 1), "fixed", None)
    return entrants


def _journal(raw, expected):
    lines = _lines(raw, len(expected))
    require(len(lines) == len(expected), "incomplete calibration journal")
    rows = {}
    for label, (item, origin) in zip(expected, lines):
        same(item["label"], label, "wrong calibration role or slot")
        integer(item["cpu_ns"])
        rows[tuple(label)] = item, origin
    return rows


def _closure(raw, selected):
    done = compiler.decode_json(raw)
    keys(done, "hash cpu_ns wall_ns")
    require(done["hash"] == pin(selected), "missing or incorrect phase closure")
    integer(done["cpu_ns"])
    integer(done["wall_ns"])


def _accounts(plan, docs, rows, entrants, selected, programs):
    labels = [[role, slot] for role in entrants for slot in ("parent", 0, 1, 2, 3)]
    require(len(labels) * len(rows) * 4 <= 32768, "oversized calibration window")
    runs = _journal(docs["access"], labels)
    edits = _journal(docs["proposals"], [x for x in labels if x[1] != "parent"])
    tables = _machine_table(docs, runs, programs)
    entries, links = [], []
    for role, (method, memory, arm, generation) in entrants.items():
        claimed = selected["choices"][role]
        keys(claimed, "offers selected score")
        offers = claimed["offers"]
        require(type(offers) is list and len(offers) == 4, "expected four issued offers")
        winner = integer(claimed["selected"], 1)
        final = _score(claimed["score"], len(rows), 4)
        producer = programs.editor(method, memory)
        for slot in range(-1, 4):
            label = [role, "parent" if slot < 0 else slot]
            item, origin = runs[tuple(label)]
            code = item["plan"]
            table, machine = tables[code]
            require(type(item["records"]) is list and len(item["records"]) == len(rows),
                    "incomplete calibration days")
            link = dict(label=label, access=origin, solver=item["solver"], machine=machine,
                        access_cpu_ns=item["cpu_ns"], machine_cpu_ns=table["cpu_ns"],
                        origin_arm=arm, generation=generation, method=method, memory=memory)
            if slot < 0:
                require(code == programs.initial, "wrong pristine solver")
            else:
                offer = offers[slot]
                keys(offer, "plan stats")
                require(integer(offer["plan"], 1) == code, "wrong solver offer")
                same(offer["stats"], item["summary"], "offer and access totals differ")
                edit, where = edits[tuple(label)]
                programs.calibration(edit, label, method, memory, code)
                link.update(editor=producer, proposal=edit["attempt"], edit=where,
                            edit_cpu_ns=edit["cpu_ns"], unchanged=code == programs.initial)
            entries.append(record(
                "Calibration", account=origin["sha256"], entrant=role, method=method, memory=memory,
                slot=slot, plan=code, days=[_day(d, r, 4) for d, r in zip(item["records"], rows)],
                clock_radius=plan["clock_radius"], choices=table["choices"],
                score=_score(item["summary"], len(rows), 4), selected=winner, final_score=final))
            links.append(link)
    require(len({x["access"]["sha256"] for x in links}) == len(entries), "reused purchase account")
    return entries, links


def bind_calibration(raw, expected, docs):
    """Read the complete original phase. Never select a subset or rank in Python."""
    plan = select_calibration(raw, expected)
    sources = plan["sources"]
    require(type(docs) is dict and set(docs) == SLOTS and all(type(v) is bytes for v in docs.values())
            and sum(map(len, docs.values())) <= compiler.MAX_WIRE_BYTES, "wrong or oversized originals")
    require(all(pin(v) == sources[k] for k, v in docs.items()), "calibration original changed")
    prior = select_history(docs["learning_plan"], sources["learning_plan"])
    for key in ("setup", "policies", "editor", "solver", "learning", "closure"):
        slot = "learning_closure" if key == "closure" else key
        require(prior["sources"][key] == sources[slot], "learning and calibration originals disagree")
    for key in ("access", "proposals", "machines", "positions", "start"):
        require(sources[key] not in prior["sources"].values(), "reused learning journal or roster")
    _closure(docs["learning_closure"], docs["learning"])
    _closure(docs["closure"], docs["selection"])
    try:
        setup, policies, learning, start, positions, selected = (
            compiler.decode_json(docs[key])
            for key in ("setup", "policies", "learning", "start", "positions", "selection"))
        same(start, dict(host=setup, stage="select"), "wrong setup or phase")
        keys(learning, "ancestry fixed summary proposals access review machines")
        keys(selected, "parent choices roster proposals access machines")
        require(selected["parent"] == sources["learning"], "selection has another parent")
        for k in ("access", "proposals", "machines", "review"):
            require(learning[k] == prior["sources"][k], "unbound learning journal")
            if k != "review":
                require(selected[k] == sources[k], "unbound calibration journal")
        programs = InquiryPrograms(docs["editor"], docs["solver"], setup, policies)
        integer(setup["budget"], 4, 4)
        entrants = _lineage(plan, prior, setup, learning, programs)
        choices = selected["choices"]
        require(type(choices) is dict and set(choices) == set(entrants), "missing or extra entrant")
        direct = dict(setup["controls"], fixed=learning["fixed"])
        same(selected["roster"], {**direct, **{k: v["selected"] for k, v in choices.items()}},
             "assignment differs from recorded selection or direct controls")
        rows = _roster(positions, plan)
        entries, links = _accounts(plan, docs, rows, entrants, selected, programs)
        wire = compiler.canonical({"entries": entries})
        report = dict(format=FORMAT, declaration=expected, sources=sources, entrants=list(entrants),
                      direct=direct, accounts=links, clock_radius=plan["clock_radius"],
                      reserved_per_profile=4, reconstructed_unit_price=1, missing=positions["missing"],
                      historical_core=setup["core"], inputs_sha256=pin(wire),
                      historical_execution_replayed=False, scientific_qualification=False,
                      authenticated=False, rsi_eligibility=False)
        report["identity"] = compiler.digest(report)
        return wire, report
    except LanguageError:
        raise
    except (KeyError, ValueError, TypeError, IndexError, AttributeError, OverflowError) as exc:
        raise LanguageError("INQUIRY_HISTORY", "malformed calibration history") from exc


def project_calibration(plan, expected, docs, directory, expected_manifest=None):
    wire, report = bind_calibration(plan, expected, docs)
    return _store_projection("calibration-plan.json", plan, wire, report, directory, expected_manifest)
