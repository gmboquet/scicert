"""Lower a scientific source declaration to the finite frame checked by the promotion gate."""
from copy import deepcopy

from scicert.campaign import decision_transfer, identification_promotion, promotion_panel
from scicert.campaign.promotion import _name as promotion_name
from scicert.core.codec import canonical, decode
from scicert.core.errors import VerificationError, require
from scicert.evidence.measurement_context import label
from scicert.numerics.rational import rational

from .ast import LanguageError

PROFILE = "scientific_methods.stratified_decision_frame"
FORMAT = "scicert-language-stratified-decision-frame/1"
REQUEST = "scicert-stratified-decision-frame-request/1"
ARGUMENTS = ("axes", "cells", "alpha", "minimum_block_gain", "maximum_winning_blocks")


def _integer(wire):
    value = rational(wire, 128)
    require(value.denominator == 1, "DECISION_FRAME_INTEGER")
    return value.numerator


def _axes(original):
    require(type(original) is dict, "DECISION_TRANSFER_DESIGN")
    axes = deepcopy(original)
    for axis in axes.values():
        if type(axis) is dict and axis.get("kind") == "quantity":
            chart = axis.get("unit")
            require(type(chart) is dict and type(chart.get("type")) is dict, "MEASURE_TYPE")
            exponents = chart["type"].get("dimension")
            require(type(exponents) is list, "MEASURE_TYPE")
            chart["type"]["dimension"] = [_integer(d) for d in exponents]
    return axes


def lower(value):
    """Derive both gate sections from a single nested inventory in authored order."""
    require(type(value) is dict and set(value) == {"format", *ARGUMENTS} and value["format"] == FORMAT,
            "DECISION_FRAME_FIELDS")
    alpha, margin = value["alpha"], value["minimum_block_gain"]
    require(0 < rational(alpha, 128) < 1 and 0 <= rational(margin, 128) < 1, "PROMOTION_BLOCK_TEST")
    source_cells = value["cells"]
    require(type(source_cells) is list and 2 <= len(source_cells) <= 1024, "DECISION_FRAME_CELLS")
    cases, sites, assignment, cells, strata = [], {}, {}, [], []
    blocks = set()
    for cell in source_cells:
        require(type(cell) is dict and set(cell) == {"name", "levels", "blocks", "alpha_share", "sample_blocks",
                                                     *decision_transfer.THRESHOLDS}, "DECISION_FRAME_CELL_FIELDS")
        require(label(cell["name"]) and type(cell["blocks"]) is list and cell["blocks"], "DECISION_FRAME_CELL")
        group, members = [], []
        for block in cell["blocks"]:
            require(type(block) is dict and set(block) == {"name", "sites"} and type(block["sites"]) is list
                    and block["sites"], "DECISION_FRAME_BLOCK_FIELDS")
            name = block["name"]
            promotion_name(name)
            require(name not in blocks, "DECISION_FRAME_REUSED_BLOCK")
            blocks.add(name)
            members.append(name)
            for site in block["sites"]:
                require(type(site) is dict and set(site) == {"case", "channel", "support"}, "DECISION_FRAME_SITE_FIELDS")
                case = site["case"]
                promotion_name(case)
                require(case not in sites and len(cases) < 1024, "DECISION_FRAME_CASE_INVENTORY")
                sites[case] = {"channel": site["channel"], "support": site["support"]}
                assignment[case] = name
                group.append(case)
                cases.append(case)
        cells.append({"levels": cell["levels"], "cases": group, **{k: cell[k] for k in decision_transfer.THRESHOLDS}})
        strata.append({"name": cell["name"], "blocks": members, "sample_blocks": _integer(cell["sample_blocks"]),
                       "alpha_share": cell["alpha_share"]})
    design = {"rule": decision_transfer.RULE, "axes": _axes(value["axes"]), "sites": sites, "cells": cells}
    test = {"null": promotion_panel.NULL, "minimum_block_gain": margin, "alpha": alpha, "case_blocks": assignment,
            "finite_panel": {"rule": promotion_panel.STRATIFIED, "strata": strata,
                             "maximum_winning_blocks": _integer(value["maximum_winning_blocks"])}}
    frame = {"cases": cases, "decision_transfer": design, "paired_skill_test": test}
    promotion_panel.validate(test, cases)
    decision_transfer.validate({**frame, "decision_scoring": {"rule": identification_promotion.TREE}})
    return frame


def source_design(source, binding, *, dependencies=()):
    """Recover the selected design exclusively from the host's supplied original module bytes."""
    from .parser import parse
    from .scientific import bind_source

    require(type(source) is bytes and label(binding), "DECISION_FRAME_SOURCE_BINDING")
    try:
        root = parse(source)
        for node in root.declarations:
            if node.kind == "foreign" or node.kind == "function" and node["effects"] != ("pure",):
                raise LanguageError("DECISION_FRAME_EFFECT", "A registered frame must use only pure functions", node.span)
        selected = bind_source(source, dependencies=dependencies).binding(binding)
        require(selected.category == "validation" and selected.profile == PROFILE, "DECISION_FRAME_SOURCE_BINDING")
        return lower(selected.value)
    except LanguageError as error:
        raise VerificationError(error.code, error.message, f"{error.span.line}:{error.span.column}") from error


def evaluate(value, request):
    design = lower(value)
    original = decode(request)
    require(type(original) is dict and set(original) == {"format", "design"} and original["format"] == REQUEST
            and canonical(original["design"]) == canonical(design), "DECISION_FRAME_REQUEST_MISMATCH")
    return {"design": design, "status": "DESIGN_MATCHED", "population_case_count": len(design["cases"]),
            "physical_membership_verified": False, "observations_opened": False, "promotion_authorized": False}
