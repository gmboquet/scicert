"""Admit a frozen set of process comparisons, without reading held outcomes.

The author supplies the law, contrast, discriminating observation and
eligibility premise. Independent warrants are scoped to the actual model.
The regional clock and catchment graph still govern every comparison.
"""
from fractions import Fraction as Q
from math import comb

from scicert.core.codec import raw_digest
from ..ast import export
from ..compiler import digest
from ..physical_source import _text
from .balance import require, wire
from .experiment import fields
from .forecast_data import _ID, _need, _pin, _rows, _stamp
from .forecast_polynomial import Source, OpenBound, need, constant

REFERENCE = "source-derived-water-balance/v1"
ELIGIBILITY = ("site", "model_sha256", "process", "channel", "status", "reason",
               "through", "available_at", "design_sha256", "mask_sha256",
               "domain_sha256", "measurement_plan_sha256", "independence_sha256")
PROCESSES = ("infiltration", "evaporation", "routing")
REQUIRES = ("applicability", "contrast", "prediction", "measurement", "channel")
STATUS = ("eligible", "excluded", "unresolved")


def contract(node, model=None):
    spec = fields(node, "eligibility "+" ".join(PROCESSES))
    processes = {}
    for key in PROCESSES:
        claim = fields(spec[key], "law "+" ".join(REQUIRES))
        row = {k: _text(n) for k,n in claim.items()}
        require(all(x.strip() for x in row.values()) and _ID.fullmatch(row["channel"]),
                "Name a law, physical contrast, eligible regime and measurement channel", spec[key])
        if model is not None:
            checked = model._checked
            law = next((n for n in checked.module.declarations if n.kind == "function"
                        and n["name"] == row["law"]), None)
            require(law is not None and law["effects"] == ("pure",), "Name a pure source law", claim["law"])
            require((key == "routing") == (row["law"] == "stage_release"),
                    "Routing must bind the operating-stage law", claim["law"])
            row.update(span=export(law.span),
                       declaration_sha256=raw_digest(checked.module.source[law.span.start:law.span.end]))
        processes[key] = row
    for col in ("law", "channel"):
        require(len({p[col].casefold() for p in processes.values()}) == len(processes),
                "Use distinct laws and discriminating observations", node)
    return {"eligibility": _text(spec["eligibility"]), "processes": processes,
            "reference": REFERENCE, "columns": list(ELIGIBILITY),
            "coverage": "No independent measurement was read to determine eligibility."}


def bind(model, node, basins, raw, freeze):
    declared = contract(node, model)
    app = declared["processes"]
    # Separate source revisions can share a single pre-enrolled table.
    # Neither evidence for a parent nor eligibility in another basin transfers.
    seen = set()
    for b in basins.values():
        b["origin"]["processes"] = {}
    for row, line in _rows(raw, ELIGIBILITY, 65536):
        site, key = row["site"], row["process"]
        revision = _pin(row["model_sha256"])
        _need(site in basins and key in app, "Unknown process or site in eligibility record")
        issue = site, revision, key
        _need(issue not in seen, "Duplicate process eligibility decision")
        seen.add(issue)
        if revision != model.source_sha256:
            continue
        b = basins[site]
        origin = b["origin"]
        if "mask_sha256" not in origin:
            continue
        _need(row["status"] in STATUS and _ID.fullmatch(row["reason"]), "Invalid process disposition")
        _need(row["channel"] == app[key]["channel"], "Changed discriminating observation")
        through, ready = _stamp(row["through"]), _stamp(row["available_at"])
        _need(through <= ready, "Process support postdates availability")
        reason = None
        for k in ELIGIBILITY[8:]:
            if row[k] == "-":
                reason = reason or "missing_"+k.removesuffix("_sha256")
            else:
                _pin(row[k])
        if not reason:
            _need(row["mask_sha256"] == origin["mask_sha256"] and row["design_sha256"] == origin["design"],
                  "Process belongs to a different mask or design")
        if ready > freeze:
            reason = "late_process_evidence"
        if row["status"] != "eligible":
            reason = row["status"]+"_"+row["reason"]
        origin["processes"][key] = dict(channel=row["channel"], row_sha256=line,
                                        designation=row["status"], available_at=ready, reason=reason)
        if reason:
            b["unavailable"].append(reason+":"+key)
        else:
            b["available_at"] = max(b["available_at"], ready)
    for site, b in basins.items():
        origin = b["origin"]
        for key in PROCESSES:
            if key not in origin["processes"]:
                b["unavailable"].append("missing_process_eligibility:"+key)
        origin["parameters_sha256"] = digest({"prior": origin["parameters_sha256"],
                                               "binding": origin["processes"], "contract": declared})
        if b["unavailable"]:
            continue
        for case, item in b["alternatives"].items():
            try:
                item["boundary_method"] = stage_law(model, item["stage"])
                # The declarations must contribute to the named physical
                # outputs. Inspect the accepted source, never a decision log.
                dependencies(model, app, {k: constant(q) for k,q in item["parameters"].items()})
            except OpenBound as exc:
                b["unavailable"].append("open_process_law:"+case+":"+str(exc))
    return declared


def dependencies(model, claims, parameters):
    """Check algebraic dependence, including cancellations and indirect calls.

    Add one formal perturbation to a pure scalar law. The accepted stock
    equations must still conserve water. Trace the perturbation to the
    named transfer before numerical substitution. This checks connectivity,
    not the empirical direction of the response or field identifiability.
    """
    from ..modules import _expression_path
    from .forecast_polynomial import add
    from .forecast_generator import _symbols
    from .forecast_model import _FIELDS

    class Perturbed(Source):
        def expr(self, node, env, depth=0):
            value = super().expr(node, env, depth)
            if node.kind == "call" and _expression_path(node["callee"]) == (name,):
                need(isinstance(value, dict) and all(isinstance(k, tuple) for k in value),
                     "expected a scalar replacement")
                return add(value, {("perturbation",): Q(1)})
            return value

    for key in ("infiltration", "evaporation"):
        name = claims[key]["law"]
        law = Perturbed(model._checked)
        record = law.accepted(_symbols(_FIELDS["Stores"]), parameters, _symbols(_FIELDS["Weather"]))
        need(any("perturbation" in powers for powers in record["transfers"][key]),
             "unconnected "+key+" replacement")


def stage_law(model, stage):
    """Derive monotonicity on the complete head interval, not two probe values."""
    source = Source(model._checked)
    node = source.nodes["stage_release"]
    free, stop, value = (Q(stage[key]) for key in ("free_level_m", "blocking_level_m", "tailwater_m"))
    rate, expected = Q(stage["free_rate_per_s"]), Q(stage["rate_per_s"])
    # z is the remaining fraction of available head, from blocked to free.
    env = dict(free_rate=constant(rate), free_level=constant(free), blocking_level=constant(stop),
               tailwater={(): stop, ("z",): free-stop})
    body = node["body"]
    need(body and body[-1].kind == "return", "missing stage return")
    for stmt in body[:-1]:
        need(stmt.kind == "let", "non-polynomial stage branch")
        env[stmt["name"]] = source.expr(stmt["value"], env)
    poly = source.expr(body[-1]["value"], env)
    need(poly and all(all(x == "z" for x in term) for term in poly), "stage response is open")
    n = max(map(len, poly))
    a = [poly.get(("z",)*k, Q(0))/rate for k in range(n+1)]
    b = [sum((a[j]*comb(i,j)/comb(n,j) for j in range(i+1)), Q(0)) for i in range(n+1)]
    need(n > 0 and b[0] == 0 and b[-1] == 1 and all(u <= v for u,v in zip(b,b[1:])),
         "stage law needs zero blocked rate, free-rate recovery and monotone head response")
    z = (stop-value)/(stop-free)
    need(sum((q*z**k for k,q in enumerate(a)), Q(0))*rate == expected, "stage substitution mismatch")
    slopes = [n*(v-u) for u,v in zip(b,b[1:])]
    request = dict(source=model.source_sha256, stage=stage, support="0 <= remaining head fraction <= 1",
                   normalized_bernstein=list(map(wire,b)), derivative_bernstein=list(map(wire,slopes)),
                   maximum_rate_sensitivity_per_m_s=wire(max(slopes)*rate/(stop-free)),
                   requires=["positive_reach_head", "constant_tailwater_support", "typed_polynomial_identity",
                             "bernstein_convex_hull_and_monotonicity", "no_reversal", "stage_and_tracer_warrants"],
                   status="pending_independent_proof")
    return {**request, "identity": digest(request)}
