"""Bind compiler fuel preservation to original host and cancellation records."""

from pathlib import Path

from ..core.budget import Budget, Limits as ProofLimits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.owned_kernel import check_owned_source
from ..language.v1 import compiler_native as native
from ..language.v1.compiler import digest, run_compiled
from ..language.v1.runtime import Limits
from ..language.v1.scheduler import AUTHORITY, RUN_FORMAT, CompiledTask, Scheduler
from .workload_measurement import BoundHostContext, RetainedHostJob, validate_workload_report


MODEL_FORMAT = "scicert-original-host-event-fixture/1"
ENVIRONMENT_FORMAT = "scicert-scl-t39-host-environment-fixture/1"
BOUNDARY_FORMAT = "scicert-source-resource-boundary-fixture/1"
FORMAT = "scicert-source-resource-relation/1"
MODULE = "SciCert.Language.V1.ResourceRelation"
INPUT_NAMESPACE = MODULE + ".Input"
CASES = ("logical-completion", "outer-deadline")
CANCELLATION = ("schedule_started", "task_cancelled", "schedule_finished")
EVENTS = {
    "COMPLETED": "completed",
    "TIMED_OUT": "deadline",
    "NOT_STARTED": "notStarted",
    "CANCELLED": "cancelledBeforeStart",
}


def read_event_model(raw, *, adopted_sha256):
    """Admit the selected before-start cancellation and censored-attempt model."""
    require(type(raw) is bytes and raw_digest(raw) == adopted_sha256, "RESOURCE_EVENT_SELECTION")
    model = decode(raw)
    require(type(model) is dict and model.keys() == {"format", "environment", "measurement", "scheduler"}
            and model["format"] == MODEL_FORMAT, "RESOURCE_EVENT_MODEL")
    policy, measured = model["environment"], model["measurement"]
    require(type(policy) is dict
            and policy.get("wall_measurement") == "host-monotonic-nanoseconds"
            and policy.get("cancellation") == "cooperative-before-ready-wave"
            and policy.get("installed_cross_host_qualification") is False, "RESOURCE_EVENT_POLICY")
    timing = ("startup_timeout_ns", "attempt_timeout_ns", "timed_out_worker_delay_ns",
              "warm_repetitions_after_deadline")
    require(type(measured) is dict and measured.keys() == {*timing, "deadline_outcome", "deadline_diagnostic"}
            and all(type(measured[name]) is int and measured[name] > 0 for name in timing)
            and measured["attempt_timeout_ns"] < measured["timed_out_worker_delay_ns"]
            and measured["warm_repetitions_after_deadline"] <= 16
            and measured["deadline_outcome"] == "TIMED_OUT"
            and measured["deadline_diagnostic"] == "HOST_ATTEMPT_DEADLINE", "RESOURCE_EVENT_DEADLINE")
    require(model["scheduler"] == {
        "external_event": "cancel-before-first-ready-wave", "events": list(CANCELLATION), "outcome": "CANCELLED",
    }, "RESOURCE_EVENT_CANCELLATION")
    return model


def _observe(context, model_sha256, job, protocol, protocol_sha256, report, logical_raw, cancellation_raw):
    require(type(context) is BoundHostContext and len(context.originals) == 5
            and type(job) is RetainedHostJob, "RESOURCE_RELATION_ORIGINALS")
    context._validate(job.environment_digest)
    source, compiled_raw, selection_raw, boundary_raw, model_raw = context.originals
    model = read_event_model(model_raw, adopted_sha256=model_sha256)
    measured = model["measurement"]
    environment = decode(context.environment_raw)
    require(environment.get("format") == ENVIRONMENT_FORMAT
            and environment.get("declared_policy") == model["environment"], "RESOURCE_RELATION_ENVIRONMENT")
    selection = decode(selection_raw)
    originals = selection.get("originals") if type(selection) is dict else None
    require(type(selection) is dict and selection.get("adopted_case_order") == list(CASES)
            and type(originals) is dict, "RESOURCE_RELATION_SELECTION")
    for name, raw in (("source", source), ("boundary", boundary_raw), ("events", model_raw)):
        original = originals.get(name)
        require(type(original) is dict
                and original.get("bytes") == len(raw) and original.get("sha256") == raw_digest(raw),
                "RESOURCE_RELATION_SELECTION")

    report = validate_workload_report(protocol, adopted_digest=protocol_sha256, report=report)
    plan = decode(protocol)
    require(plan["task"] == "SCL-T39" and report["host"] == environment.get("hardware")
            and all(plan[name] == measured[name] for name in ("startup_timeout_ns", "attempt_timeout_ns")),
            "RESOURCE_RELATION_ENVIRONMENT")
    logical_pin = raw_digest(logical_raw)
    scope_pin = raw_digest(selection_raw)
    job_pin = job.identity()
    require(plan["cases"] == [
        {"id": case, "role": "verifier", "job": "bound-compiled-arithmetic",
         "implementation": job_pin, "input": raw_digest(canonical({"case": case, "relation_sha256": scope_pin})),
         "reference": logical_pin, "sessions": 1, "warm_repetitions": warm}
        for case, warm in zip(CASES, (0, measured["warm_repetitions_after_deadline"]), strict=True)
    ], "RESOURCE_RELATION_PLAN")
    complete, deadline, *warm = report["attempts"]
    require(complete["status"] == "COMPLETED" and complete["result_digest"] == logical_pin
            and deadline["status"] == measured["deadline_outcome"]
            and deadline["diagnostic"] == measured["deadline_diagnostic"]
            and all(row["status"] == "NOT_STARTED" for row in warm), "RESOURCE_RELATION_ATTEMPTS")

    boundary = decode(boundary_raw)
    require(type(boundary) is dict and boundary.get("format") == BOUNDARY_FORMAT
            and type(boundary.get("success_budget")) is int
            and boundary["success_budget"] > 0, "RESOURCE_RELATION_FUEL")
    limits = Limits(max_steps=boundary["success_budget"])
    compiled = decode(compiled_raw)
    evidence = native.prepare_native(source, compiled, limits=limits)
    require(evidence["profile"] == native.PROFILE and not native._uses_point(evidence["native_source"])
            and evidence["execution"]["status"] == "SUCCESS"
            and evidence["execution"]["value"] == boundary.get("expected_value"),
            "RESOURCE_RELATION_NATIVE_PROFILE")
    logical = run_compiled(source, compiled, limits=limits)
    require(logical_raw == canonical(logical) and logical["steps"] == evidence["execution"]["steps"],
            "RESOURCE_RELATION_LOGICAL_OUTPUT")

    cancelled = decode(cancellation_raw)
    require(type(cancelled) is dict and cancelled.get("format") == RUN_FORMAT
            and type(cancelled.get("checkpoint")) is dict
            and cancelled.get("authority") == AUTHORITY
            and cancelled.get("identity") == digest({k: v for k, v in cancelled.items() if k != "identity"}),
            "RESOURCE_RELATION_CANCELLATION")
    checkpoint = cancelled["checkpoint"]
    task = CompiledTask("arithmetic", source, compiled)
    Scheduler([task], limits=limits, environment_identity=job.environment_digest, checkpoint=checkpoint)
    traces = cancelled.get("trace")
    result = checkpoint["results"][task.name]
    require(type(traces) is list and all(type(row) is dict for row in traces)
            and [row.get("event") for row in traces] == list(CANCELLATION)
            and traces[0].get("environment_identity") == job.environment_digest
            and traces[0].get("resumed") is False
            and traces[1].get("task_identity") == task.identity
            and traces[1].get("diagnostic") == result["diagnostic"]
            and type(result["diagnostic"]) is dict and result["diagnostic"].get("code") == "CANCEL_REQUESTED"
            and cancelled.get("outcome") == checkpoint["outcome"] == result["status"] == "CANCELLED"
            and cancelled.get("plan_identity") == checkpoint["plan"]["identity"]
            and cancelled.get("attempts") == checkpoint["attempts"] == []
            and cancelled.get("results") == checkpoint["results"] and traces == checkpoint["trace"]
            and all(result[field] is None for field in ("receipt", "value", "attempt", "origin")),
            "RESOURCE_RELATION_CANCELLATION")
    return source, evidence, report["attempts"], measured


def _render(source, evidence, attempts, measured):
    def option(value):
        return "none" if value is None else f"(some {value})"

    observations = [
        f"⟨.{EVENTS[row['status']]}, {option(row['parent_ns'])}, {option(row['wall_time_ns'])}, "
        f"{option(row['cpu_time_ns'])}, {row['latency_lower_ns']}, {option(row['latency_upper_ns'])}, "
        f"{'true' if row['result_digest'] is not None else 'false'}⟩"
        for row in attempts
    ]
    observations.append("⟨.cancelledBeforeStart, none, none, none, 0, none, false⟩")
    original = native.render_native_proof(evidence, original_source=source)
    return f"""import {MODULE}
{original}
namespace {INPUT_NAMESPACE}
open SciCert.Language.V1.CompilerNative
open SciCert.Language.V1.CompilerNative.Input

def deadlineNs : Nat := {measured["attempt_timeout_ns"]}
def warmCount : Nat := {measured["warm_repetitions_after_deadline"]}
def observed : List Observation := [{", ".join(observations)}]

theorem admitted_schedule :
    observed.map Observation.event =
      [.completed, .deadline] ++ List.replicate warmCount .notStarted ++ [.cancelledBeforeStart] := by
  decide +kernel

theorem admitted_observations : observed.all (fun row => row.valid deadlineNs) = true := by
  decide +kernel

theorem original_schedule_preserved :
    observed.map (fun row => observedOutcome row
      (runSource executionLimits expressionStart declarationStart sourceTerm)) =
    observed.map (fun row => observedOutcome row
      (runIR executionLimits declarationStart irTerm)) :=
  preserve_schedule observed _ _ meaning_preservation

#print axioms admitted_schedule
#print axioms admitted_observations
#print axioms original_schedule_preserved
end {INPUT_NAMESPACE}
"""


def prove_resource_relation(context, *, adopted_model_sha256, job, protocol, adopted_protocol_sha256,
                            report, logical_output, cancellation, adopted_observations,
                            installation, proof_source, budget=None):
    """Check one measured scalar execution and its selected external events."""
    originals = {"host_report": report, "logical_output": logical_output, "cancellation": cancellation}
    require(all(type(raw) is bytes for raw in originals.values()), "RESOURCE_RELATION_ORIGINALS")
    pins = {role: raw_digest(raw) for role, raw in originals.items()}
    require(type(adopted_observations) is dict and adopted_observations == pins,
            "RESOURCE_RELATION_OBSERVATION_SELECTION")
    source, evidence, attempts, measured = _observe(
        context, adopted_model_sha256, job, protocol, adopted_protocol_sha256,
        report, logical_output, cancellation,
    )
    names = [INPUT_NAMESPACE + "." + name
             for name in ("admitted_schedule", "admitted_observations", "original_schedule_preserved")]
    checked = check_owned_source(
        installation, [native.MODULE, MODULE],
        [*native.METHOD_AUDITS, MODULE + ".preserve_schedule", MODULE + ".interrupted_has_no_logical_outcome"],
        [*native.INPUT_AUDITS, *names], _render(source, evidence, attempts, measured),
        proof_source, budget or Budget(ProofLimits(seconds=280)),
        helpers=[*native._helpers(), Path(__file__), Path(__file__).with_name("workload_measurement.py"),
                 Path(native.__file__).with_name("scheduler.py")],
    )
    return {
        "format": FORMAT,
        "originals": {"source": raw_digest(source), "environment": job.environment_digest,
                      "model": adopted_model_sha256, "protocol": adopted_protocol_sha256,
                      "compiled": raw_digest(context.originals[1]), "job_source": raw_digest(job.source),
                      **pins},
        "logical_fuel": evidence["execution"]["steps"],
        "external_events": [*[row["status"] for row in attempts], "CANCELLED"],
        "verification": checked,
        "host_observation_authenticated": False,
        "cross_machine_timing_equivalence": False,
    }
