"""Construct an inhabitant of the model-defined compartment trajectory class.

The witness uses the lower corner of the Cartesian initial box and constant
lower inflow on each stage. For a discrete map we replay that trajectory
exactly. For a constant Metzler generator, variation of constants defines a
unique nonnegative solution for those piecewise constant inputs. Its values
can be irrational. We check a rational upper bound on its total throughout
each step; Euler knot values are never substituted for the real trajectory.
"""
from fractions import Fraction

from .codec import canonical, decode, raw_digest
from .errors import VerificationError, require
from ..evidence.attestations import attachment_bytes
from ..numerics import compartment_memory as memory
from ..numerics.compartment_discretization import local_defect
from ..numerics.swept_receiver import _wire

RULE = "nonempty-compartment-box/v1"
PREDICATE = "compartment_domain_nonempty/v1"
ERROR_RULE = "compartment-memory-error/v1"
ERROR_PREDICATE = "compartment_reduction_error/v1"
DOMAIN = "scicert-compartment-admissible-domain/1"
ENVIRONMENT_PROFILE = "compartment-box-trajectory/v1"


def _inputs(verifier, payload):
    from ..language.v1 import modules, scientific
    from ..language.v1.ast import LanguageError

    refs = [payload[k] for k in ("request", "model", "forcing", "source")]
    dependencies = payload["dependencies"]
    pins = [r["sha256"] for r in dependencies]
    require(len(pins) < modules.MAX_MODULES and pins == sorted(set(pins)), "COMPARTMENT_DOMAIN_DEPENDENCIES")
    require(sum(r["bytes"] for r in [*refs, *dependencies]) <= verifier.budget.limits.bytes, "BYTE_LIMIT")
    require(refs[3]["bytes"] <= modules.MAX_SOURCE_BYTES and all(r["bytes"] <= modules.MAX_SOURCE_BYTES for r in dependencies)
            and refs[3]["bytes"] + sum(r["bytes"] for r in dependencies) <= modules.MAX_TOTAL_BYTES, "MODULE_RESOURCE_LIMIT")
    request, model, forcing, source = (attachment_bytes(r, verifier.attachments) for r in refs)
    q = decode(request, verifier.budget.limits)
    memory._fields(q, ("format", *memory.ARGUMENTS))
    require(q["format"] == memory.REQUEST and q["model_digest"] == refs[1]["sha256"]
            and q["forcing_digest"] == refs[2]["sha256"], "COMPARTMENT_DOMAIN_ORIGINAL")
    try:
        bound = scientific.bind_source(source, dependencies=[attachment_bytes(r, verifier.attachments) for r in dependencies])
        binding = bound.binding(payload["binding"])
        require(binding.profile == "compartment_memory_reduction" and binding.category == "inference",
                "COMPARTMENT_DOMAIN_SOURCE")
        args = memory.source_arguments(binding.value)
        require(bound.source_sha256 == refs[3]["sha256"] and canonical(args) == canonical({k: q[k] for k in memory.ARGUMENTS}),
                "COMPARTMENT_DOMAIN_SOURCE")
    except LanguageError as err:
        raise VerificationError(err.code, err.message) from err
    scope = {"source": refs[3]["sha256"], "dependencies": pins, "binding": payload["binding"], "request": refs[0]["sha256"]}
    return q, decode(model, verifier.budget.limits), decode(forcing, verifier.budget.limits), scope, bound.module_lock_sha256


def _inhabit(q, model, forcing, budget):
    generator, transition, norm, initial, step, cap, closed = memory._model(model, q, budget)
    count, stages = memory._schedule(forcing, model, q, step, initial, budget)
    require(model["input_support"] == "cartesian-box", "OPEN_GUARD",
            "Outer bounds alone admit an empty input image; no jointly admissible trajectory is established")
    alg = memory.Algebra(budget)
    nominal = [a for a, _ in initial]
    total_upper = peak_upper = alg.total(nominal)
    error = Fraction(0)
    loss = min(-v for v in alg.sums(generator)) if norm is not None else None
    history = []
    for repeat, low, _ in stages:
        history.append({"steps": repeat, "constant_rate": [_wire(v) for v in low]})
        amount = [budget.fraction(step*v) for v in low]
        rate = alg.total(low)
        if norm is not None and not closed:
            source_defect = local_defect(generator, norm, 0, low, low, step, budget=budget)
            mass_coefficient = budget.fraction(step*step*norm/2)
        for _ in range(repeat):
            previous_mass = alg.total(nominal)
            nominal = alg.add(alg.apply(transition, nominal), amount)
            mass = alg.total(nominal)
            if norm is None or closed:
                # A closed ODE has exact scalar balance M' = sum(low).
                # Inflow is nonnegative so its step maximum is its ending mass.
                through = mass if norm is not None else max(previous_mass, mass)
                require(through <= cap, "COMPARTMENT_DOMAIN_EMPTY",
                        "The componentwise smallest admitted history already exceeds the inventory cap")
                total_upper = mass
            else:
                # exp(tG) is a positive l1 contraction. Compare the solution
                # with its Euler chord for the same *constant* lower inflow.
                # Bound the whole step, including every time between its knots.
                error = budget.fraction(error + source_defect + mass_coefficient*total_upper)
                through = min(budget.fraction(total_upper + step*rate),
                              budget.fraction(max(previous_mass, mass) + error))
                if loss > 0:
                    through = min(through, max(total_upper, budget.fraction(rate/loss)))
                require(through <= cap, "OPEN_GUARD", "The continuous witness has no sufficient whole-step inventory bound")
                total_upper = min(through, budget.fraction(mass+error))
            peak_upper = max(peak_upper, through)
    return {"initial_inventory": [_wire(a) for a, _ in initial], "inflow_history": history,
            "number_of_steps": count, "step_seconds": _wire(step), "inventory_unit": q["unit"],
            "maximum_total": _wire(cap), "witness_total_upper_over_horizon": _wire(peak_upper),
            "trajectory_definition": "piecewise-constant-forced-linear-ode" if norm is not None else "exact-linear-recurrence",
            "exact_discrete_endpoint": None if norm is not None else [_wire(x) for x in nominal]}


def _descriptor(q, model):
    return {"format": DOMAIN, "model_digest": q["model_digest"], "forcing_digest": q["forcing_digest"],
                  "window": q["window"], "time_datum": model["time_datum"], "frame": model["frame"],
                  "input_support": model["input_support"],
                  "time_support": "grid-knots" if model["dynamics"] == "discrete-transfer" else "continuous-with-linear-reconstruction"}


def prove(verifier, domain_ref):
    """Verify the originals and construct a witness in the full-model class."""
    payload = verifier.payload(domain_ref)
    q, model, forcing, scope, module_lock = _inputs(verifier, payload)
    witness = _inhabit(q, model, forcing, verifier.budget)
    descriptor = _descriptor(q, model)
    return {"kind": "nonempty", "compartment_domain": domain_ref, "domain": descriptor, "subject": scope,
            "witness": witness, "module_lock_sha256": module_lock, "model_domain_inhabited": True, "physical_joint_attainability_established": False,
            "empirical_validation_established": False}


def prove_error(verifier, domain_ref):
    """Check the same-input discrete target error over every knot of an inhabited box."""
    q, model, forcing, scope, module_lock = _inputs(verifier, verifier.payload(domain_ref))
    memory.check_arguments({key: q[key] for key in memory.ARGUMENTS})
    require(type(model) is dict, "COMPARTMENT_MEMORY_FIELDS")
    require(model.get("dynamics") == "discrete-transfer" and model.get("input_support") == "cartesian-box",
            "UNRESOLVED_OBLIGATION", "This predicate requires a discrete map with joint Cartesian input support")
    report = memory._evaluate_inputs(q, model, forcing, scope["request"], verifier.budget)
    require(report["status"] != "WITNESSED_TOLERANCE_VIOLATION", "COMPARTMENT_REDUCTION_COUNTEREXAMPLE",
            "An admissible upper-corner history exceeds the adopted target tolerance at a grid knot")
    require(report["status"] == "BOUND_VERIFIED", "UNRESOLVED_OBLIGATION")
    return {"kind": "compartment-reduction-error", "compartment_domain": domain_ref, "domain": _descriptor(q, model),
            "state_dimension": len(model["compartments"]),
            "subject": scope, "module_lock_sha256": module_lock, "target": q["target"], "unit": q["unit"],
            "retained": q["retained"], "memory_steps": q["memory_steps"], "knot_count": len(report["knots"]),
            "maximum_error_upper": report["maximum_error_upper"], "maximum_absolute_error": q["maximum_absolute_error"],
            "error_scope": "all rational initial inventories and rate histories in the adopted box at every discrete knot",
            "physical_joint_attainability_established": False, "empirical_validation_established": False}


def matches_gate(metadata, receipt):
    """Join only a recomputed source, mathematical class and independent gate."""
    scope = metadata.get("subject")
    if not metadata.get("model_domain_inhabited") or type(scope) is not dict:
        return False
    return (metadata["domain"] == receipt.get("domain")
            and all(receipt.get("subject", {}).get(key) == value for key, value in scope.items()))


def current_dependencies(verifier, reference, metadata):
    """Evidence, code and descriptor identities that current policy may withdraw."""
    keys = set(verifier.graph.order(reference))
    objects = [verifier.graph.objects[k] for k in keys]
    for obj in objects:
        if obj["kind"] == "environment":
            keys.update(obj["payload"][k] for k in ("checker_build", "registry_digest"))
    pending = [obj["payload"] for obj in objects]
    while pending:
        verifier.budget.tick()
        value = pending.pop()
        if type(value) is list:
            pending.extend(value)
        elif type(value) is dict:
            if set(value) == {"sha256", "bytes", "media_type"}:
                keys.add(value["sha256"])
            else:
                pending.extend(value.values())
    keys.update((metadata["domain"]["time_datum"], metadata["domain"]["frame"]))
    keys.add(raw_digest(canonical(metadata["domain"])))
    if metadata["module_lock_sha256"] is not None:
        keys.add(metadata["module_lock_sha256"])
    return keys
