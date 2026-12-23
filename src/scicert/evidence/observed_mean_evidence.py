"""Bind a selected mean-report proof subject to its ordered study originals."""

from collections.abc import Mapping

from ..core.budget import Budget
from ..core.codec import canonical, decode, digest, raw_digest
from ..core.errors import require
from ..core.proof_program import elaborate, outcome
from .geolean_handoff_common import fields, original_reader, verify_source_index


SELECTION = "scicert-observed-mean-evidence-selection/1"
ACQUISITION = "scicert-observed-mean-acquisition/1"
SAMPLE = "scicert-observed-mean-sample/1"
EXECUTION = "scicert-observed-mean-execution/1"
EVALUATION = "scicert-observed-mean-evaluation/1"
PARTITION = "scicert-observed-mean-partition/1"
RESULT = "scicert-observed-mean-proof-input/1"
THEOREM = "GeoLean.Statistics.MeanReportSource.replayObservedArithmetic_sound"
ROLES = ("program", "request", "report", "acquisition", "execution", "partition")


def _index(value, read, budget):
    return verify_source_index(value, read, budget, prefix="OBSERVED_MEAN")


def _raw(value, read, budget):
    pin = _index(value, read, budget)
    return read(pin, value["bytes"])


def _document(value, read, budget, keys, kind, code):
    document = fields(decode(_raw(value, read, budget), budget.limits), ("format", *keys), code)
    require(document["format"] == kind, code)
    return document


def _samples(acquisition, execution, claim, procedure, read, budget):
    samples, evaluations = acquisition["samples"], execution["evaluations"]
    code = "OBSERVED_MEAN_ROSTER"
    require(type(samples) is list and type(evaluations) is list
            and len(samples) == len(evaluations) == len(claim["inputs"]) == len(claim["values"]), code)
    seen = set()
    for ordinal, (sample_ref, eval_ref, expected_input, expected_value) in enumerate(
        zip(samples, evaluations, claim["inputs"], claim["values"], strict=True)
    ):
        sample = _document(sample_ref, read, budget, ("ordinal", "input", "measurement"), SAMPLE, "OBSERVED_MEAN_SAMPLE")
        require(type(sample["ordinal"]) is int and sample["ordinal"] == ordinal
                and canonical(sample["input"], budget.limits) == canonical(expected_input, budget.limits), "OBSERVED_MEAN_SAMPLE")
        original = _index(sample["measurement"], read, budget)
        require(original not in seen, "OBSERVED_MEAN_DUPLICATE_MEASUREMENT")
        seen.add(original)
        evaluation = _document(eval_ref, read, budget, ("sample", "procedure", "value", "output_original"),
                               EVALUATION, "OBSERVED_MEAN_EVALUATION")
        require(evaluation["sample"] == sample_ref and evaluation["procedure"] == procedure
                and evaluation["value"] == expected_value, "OBSERVED_MEAN_RECORD_EQUALITY")
        _index(evaluation["output_original"], read, budget)
    return seen


def prepare_observed_mean_evidence(selection_raw, *, adopted_digest, originals, budget=None):
    """Prepare original acquisition, execution, partition and report evidence on one claim."""
    budget = budget or Budget()
    limits = budget.limits
    require(type(selection_raw) is bytes and isinstance(originals, Mapping), "OBSERVED_MEAN_BYTES")
    require(len(selection_raw) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(selection_raw) == adopted_digest, "OBSERVED_MEAN_SELECTION")
    selection = fields(decode(selection_raw, limits), ("format", *ROLES), "OBSERVED_MEAN_SELECTION")
    require(selection["format"] == SELECTION, "OBSERVED_MEAN_SELECTION")
    read = original_reader(originals.__getitem__, frozenset((adopted_digest,)), prefix="OBSERVED_MEAN")

    packet, request, report_raw = (_raw(selection[role], read, budget) for role in ("program", "request", "report"))
    program = elaborate(packet, request, originals, budget)
    goal = program.goal()["claim"]
    claim = decode(report_raw, limits)
    require(goal["tag"] == "atom" and goal["profile"] == "mean-report/v1"
            and canonical(goal["claim"], limits) == canonical(claim, limits), "OBSERVED_MEAN_REPORT")
    result = outcome(program, budget)
    require(result.get("observed_record_arithmetic_established") is True, "OBSERVED_MEAN_ARITHMETIC")
    procedure = digest(claim["procedure"], limits)

    acquisition = _document(selection["acquisition"], read, budget, ("procedure", "authority", "samples"),
                            ACQUISITION, "OBSERVED_MEAN_ACQUISITION")
    execution = _document(selection["execution"], read, budget, ("procedure", "acquisition", "authority", "evaluations"),
                          EXECUTION, "OBSERVED_MEAN_EXECUTION")
    partition = _document(selection["partition"], read, budget, ("procedure", "development", "protected", "authority"),
                          PARTITION, "OBSERVED_MEAN_PARTITION")
    require(all(record["procedure"] == procedure for record in (acquisition, execution, partition))
            and execution["acquisition"] == selection["acquisition"], "OBSERVED_MEAN_PROCEDURE")
    require(partition["protected"] == acquisition["samples"] and type(partition["development"]) is list,
            "OBSERVED_MEAN_PARTITION")
    for record in (acquisition, execution, partition):
        _index(record["authority"], read, budget)
    observed = _samples(acquisition, execution, claim, procedure, read, budget)
    development = [_index(reference, read, budget) for reference in partition["development"]]
    require(len(set(development)) == len(development) and observed.isdisjoint(development), "OBSERVED_MEAN_DATA_REUSE")
    return {
        "format": RESULT, "status": "OPEN", "selection_sha256": adopted_digest,
        "originals": {role: selection[role] for role in ROLES}, "procedure_digest": procedure,
        "expected_statement": {"root": program.goal()["expected"], "theorem": THEOREM,
                               "report": selection["report"], "display": result["observed_mean_report"]},
        "assumptions": result["assumptions"], "authority_materials": {
            "acquisition": acquisition["authority"], "execution": execution["authority"], "partition": partition["authority"],
        },
        "observed_record_equality_established": True,
        "physical_acquisition_established": False, "acquisition_law_conformance_established": False,
        "uniform_execution_bound_established": False, "realized_target_membership_established": False,
        "formal_intakes": ["GEOLEAN-IN-W39-A01", "GEOLEAN-IN-W44-A02"],
    }
