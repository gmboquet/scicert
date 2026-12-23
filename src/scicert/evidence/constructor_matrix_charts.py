"""Join a reviewed restricted-measure proof to its original constructor rows."""

from ..core.errors import require
from ..core.source_correspondence import declaration_request_target
from .closed_context_originals import original_consumer_row
from .geolean_handoff_common import fields
from .physical_chart_geolean_intake import review_physical_chart_return
from .workload_measurement import _digest


_CODE = "W38_CONSTRUCTOR_CHART"
_CASES = {"2d": "TwoD", "3d": "ThreeD"}


def _bind_case(selected, case, scope, branch, context, rows, budget):
    def row(identifier, kind):
        return original_consumer_row(context, rows, identifier, kind, budget, code=_CODE + "_DECLARATION")

    chart, chart_view = row(selected["chart"], "physical-chart")
    domain, domain_view = row(chart_view["domain"], "domain")
    source_frame, _ = row(domain_view["frame"], "frame")
    physical_frame, _ = row(chart_view["physical_frame"], "frame")
    originals = {
        "chart": chart["source"], "request": chart["request"], "domain": domain["source"],
        "source_frame": source_frame["source"], "physical_frame": physical_frame["source"],
    }
    requested_target = declaration_request_target(context.declarations[chart["identifier"]])
    require({name: reference["sha256"] for name, reference in case["originals"].items()} == originals
            and case["requested_target"] == requested_target, _CODE + "_ORIGINALS")

    transport = chart_view["transport"]
    require(case["reference_names"] == {"measure": transport["measure_source"], "gradient": transport["gradient_source"],
                                       "diffusion": transport["operator_source"]}, _CODE + "_REFERENCES")
    statement_roles = ("geometry", "weak_form", "variational_target")
    names = {role: f"GeoLean.SciCertPhysicalChart.{branch}.{role}" for role in statement_roles}
    statements = scope["statements"]
    require(all(names[role] in statements for role in ("geometry", "weak_form")), _CODE + "_STATEMENTS")
    return {
        "context": context.identity, "chart": chart, "domain": domain,
        "source_frame": source_frame, "physical_frame": physical_frame,
        "transport": transport, "field_originals": case["references"],
        "statements": {role: {"declaration": name, "sha256": statements[name]}
                       for role, name in names.items() if name in statements},
    }


def bind_chart_transport(selection, *, artifacts, contexts, rows, candidate, trust, now, max_age, budget):
    """Revalidate the independently reviewed measure proof and bind both original rectangles."""
    selected = fields(selection, ("chart_selection_sha256", "formal_return_sha256", "cases"), _CODE + "_SELECTION")
    chart_pin, return_pin = (selected[role] for role in ("chart_selection_sha256", "formal_return_sha256"))
    require(_digest(chart_pin) and _digest(return_pin) and chart_pin != return_pin, _CODE + "_SELECTION")
    cases = fields(selected["cases"], _CASES, _CODE + "_CASES")
    for case in cases.values():
        fields(case, ("context", "chart"), _CODE + "_CASE")
        require(_digest(case["context"]) and case["context"] in contexts, _CODE + "_CASE")
    formal, roots = review_physical_chart_return(
        artifacts, adopted_digest=return_pin, chart_digest=chart_pin, candidate=candidate, trust=trust,
        now=now, max_age=max_age, include_chart_originals=True,
    )
    matrix_rows = {pin: {} for pin in contexts}
    for row in rows:
        matrix_rows[row["context"]][row["identifier"]] = row
    bound = {
        role: _bind_case(cases[role], case, formal["scope"], _CASES[role],
                         contexts[cases[role]["context"]], matrix_rows[cases[role]["context"]], budget)
        for role, case in formal["case_bindings"].items()
    }
    return {
        "cases": bound, "formal_return": formal,
        "restricted_measure_transport_authenticated": True,
        "conditional_variational_transport_authenticated": formal["conditional_variational_transport_authenticated"],
        "empirical_calibration_established": False,
    }, roots
