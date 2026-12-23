"""Bounded pure transitions over one projected input.

Every stage is an ordinary exact interpreter invocation. A published
value remains in that invocation's receipt and never becomes a new input.
"""
from . import compiler
from .ordered_scan import MAX_BLOCKS, MAX_RECEIPT_BYTES, MAX_STEPS, _pin, _require
from .runtime import EnumValue
from .types import Type


def initial(checked, inputs, max_stages, max_steps):
    for limit, cap in ((max_stages, MAX_BLOCKS), (max_steps, MAX_STEPS)):
        _require(type(limit) is int and 1 <= limit <= cap, "STAGE_BUDGET",
                 "declare both a bounded stage count and a cumulative step limit")
    _require("stage" not in inputs and "Stage" in checked.enums and
             checked.input_types.get("stage") == checked.binding_types.get("result") == Type("Stage")
             and not checked.structure_parameters.get("Stage"), "STAGE_INTERFACE",
             "declare an independent Stage input and Stage result")
    cases = checked.enums["Stage"]
    _require({k: len(a) for k, a in cases.items()} ==
             {"Start": 0, "More": 1, "Publish": 2, "Done": 1, "Refuse": 1}
             and cases["Publish"][0] == cases["More"][0], "STAGE_INTERFACE",
             "provide Start, More, Publish, Done and Refuse, with matching continuation types")
    return dict(inputs, stage=EnumValue("Stage", "Start"))


def advance(machine, compiled, registry, checked, inputs, store, projection):
    # Include the transformation, declaration, selection, inputs and budgets
    # through the exact projected manifest before any transition ran.
    request = dict(format="scicert-projected-stages/1", projection=compiler.digest(projection),
                   limits=projection["stage_limits"], ceilings=dict(compiler.CEILINGS),
                   receipt_byte_limit=MAX_RECEIPT_BYTES)
    count, step_limit = request["limits"]["max_stages"], request["limits"]["max_steps"]
    previous = compiler.digest(request)
    stages, publications = [], []
    used = steps = 0
    diagnostic = None
    outcome = "BUDGET_EXHAUSTED"
    while len(stages) < count and steps < step_limit:
        if used + compiler.MAX_WIRE_BYTES > MAX_RECEIPT_BYTES:
            diagnostic = {"code": "STAGE_STORAGE_LIMIT"}
            break
        limits = dict(compiler.CEILINGS)
        limits["max_steps"] = min(limits["max_steps"], step_limit-steps)
        compiler._unchanged_implementation()
        receipt = compiler._execution_receipt(machine, compiled, inputs, "result", limits,
                                              registry, checked=checked)
        raw = compiler.canonical(receipt)
        index = len(stages)
        name = f"stage-{index:06d}.json"
        store.bind(name, raw)
        used += len(raw)
        steps += receipt["steps"]
        entry = dict(index=index, file=name, sha256=_pin(raw), previous=previous,
                     receipt=receipt["identity"], steps=receipt["steps"], events=len(receipt["trace"]))
        stages.append(entry)
        previous = compiler.digest(entry)
        if receipt["outcome"] != "SUCCESS":
            outcome, diagnostic = receipt["outcome"], receipt["diagnostic"]
            break
        result = compiler.decode_value(receipt["value"])
        _require(isinstance(result, EnumValue) and result.enum_name == "Stage", "STAGE_INTERFACE",
                 "expected Stage from a checked stage program")
        if result.case == "Done":
            outcome = "SUCCESS"
            break
        if result.case == "Refuse":
            outcome, diagnostic = "SOURCE_REFUSED", {"code": "STAGE_REFUSED", "file": name}
            break
        if result.case == "Publish":
            publications.append(index)
            result = EnumValue("Stage", "More", (result.values[0],))
        if result.case != "More":
            outcome, diagnostic = "INVALID_TRANSITION", {"code": "STAGE_RESTART", "file": name}
            break
        inputs = dict(inputs, stage=result)
    if outcome == "BUDGET_EXHAUSTED" and diagnostic is None:
        diagnostic = {"code": "STAGE_COUNT_LIMIT" if len(stages) == count else "STAGE_STEP_LIMIT"}
    record = dict(request=request, stages=stages, last=previous, publications=publications,
                  outcome=outcome, steps=steps, receipt_bytes=used, diagnostic=diagnostic,
                  complete=outcome == "SUCCESS")
    record["identity"] = compiler.digest(record)
    store.bind("stages.json", compiler.canonical(record))
    return record
