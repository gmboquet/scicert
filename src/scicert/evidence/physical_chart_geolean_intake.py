"""Authenticate the GeoLean return for the exact original chart and reference roles."""

import re

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from .geolean_handoff_common import LIMITS, fields, original_reader
from .geolean_publication_return import SIGNATURE_ROLES, attestation_statement, review_published_proof
from .physical_chart_publication import assemble_physical_chart_proof_inputs
from .workload_measurement import _digest


_FORMAT = "scicert-w38-physical-chart-geolean"
_CODE = "W38_PHYSICAL_CHART_GEOLEAN"
SELECTION = _FORMAT + "-selection/1"
VARIATIONAL_SELECTION = _FORMAT + "-variational-selection/1"
HANDOFF = _FORMAT + "-handoff/1"
IMPORTS = _FORMAT + "-imports/1"
INTAKE = _FORMAT + "-intake/1"
VARIATIONAL_INTAKE = _FORMAT + "-variational-intake/1"
PREFIX = "release/w38-physical-chart-return/"
SELECTION_PATH = PREFIX + "selection.json"
METHOD_MODULES = ("GeoLean.Scientific.PhysicalChartReplay", "GeoLean.General.PhysicalChartSource",
                  "GeoLean.General.PhysicalChart", "GeoLean.General.ScientificTypes")
VARIATIONAL_METHOD_MODULES = (
    "GeoLean.Scientific.PhysicalChartVariational", *METHOD_MODULES, "GeoLean.Scientific.VariationalTransport",
)
_ROOTS = ("reference_selection_sha256", "publication_sha256", "proof_environment_sha256", *SIGNATURE_ROLES)


def return_scope(publication, revision, environment_pin):
    return {
        "publication_sha256": raw_digest(canonical(publication, LIMITS)), "geolean_revision": revision,
        "proof_environment_sha256": environment_pin,
        **{role: publication[role] for role in (
            "candidate", "trust_snapshot", "chart_selection_sha256", "reference_selection_sha256",
            "host_preparation_sha256", "statement_sha256", "statements", "required_theorems", "remaining_premises",
        )},
    }


def return_statement(handoff_pin, publication_pin, *, origin_attestation_sha256=None):
    return attestation_statement(
        _FORMAT, handoff_pin, publication_pin, origin_attestation_sha256=origin_attestation_sha256,
    )


def review_physical_chart_return(artifacts, *, adopted_digest, chart_digest, candidate, trust, now, max_age,
                                 include_chart_originals=False):
    """Rebuild the host-selected rectangular or variational publication and authenticate its return."""
    raw = artifacts.get(SELECTION_PATH)
    require(_digest(adopted_digest) and type(raw) is bytes and 0 < len(raw) <= LIMITS.bytes
            and raw_digest(raw) == adopted_digest, _CODE + "_SELECTION_PIN")
    selection = fields(decode(raw, LIMITS), ("format", "geolean_revision", *_ROOTS), _CODE + "_SELECTION")
    revision = selection["geolean_revision"]
    require(selection["format"] in (SELECTION, VARIATIONAL_SELECTION) and raw == canonical(selection, LIMITS)
            and type(revision) is str and re.fullmatch(r"[0-9a-f]{40}", revision), _CODE + "_SELECTION")
    variational = selection["format"] == VARIATIONAL_SELECTION
    blocked = trust.withdrawn | trust.advisories
    roots = (adopted_digest, trust.identity(), *(selection[role] for role in _ROOTS))
    require(all(map(_digest, roots)) and len(set(roots)) == len(roots) and blocked.isdisjoint(roots), _CODE + "_ROOTS")
    consumed = {SELECTION_PATH}
    prefix = PREFIX + "objects/"

    def take(pin):
        path = prefix + pin.removeprefix("sha256:")
        body = artifacts[path]
        consumed.add(path)
        return body

    read = original_reader(take, blocked, prefix=_CODE)
    reference_pin, publication_pin, environment_pin = (selection[role] for role in _ROOTS[:3])
    reference_selection = read(reference_pin, LIMITS.bytes)
    reference_originals = {"sha256:" + path.removeprefix(prefix): body for path, body in artifacts.items()
                           if path.startswith(prefix)}
    publication, contents = assemble_physical_chart_proof_inputs(
        artifacts, reference_selection, adopted_digest=chart_digest, reference_digest=reference_pin,
        reference_originals=reference_originals, candidate=candidate, trust=trust, now=now, max_age=max_age,
        variational=variational,
    )
    require(read(publication_pin, LIMITS.bytes) == canonical(publication, LIMITS)
            and (set(roots) - {reference_pin}).isdisjoint(contents), _CODE + "_PUBLICATION")
    for case in publication["cases"].values():
        for reference in case["references"].values():
            pin = reference["sha256"]
            require(read(pin, reference["bytes"]) == contents[pin], _CODE + "_REFERENCE")
    scope = return_scope(publication, revision, environment_pin)
    method_modules = VARIATIONAL_METHOD_MODULES if variational else METHOD_MODULES
    checked = review_published_proof(
        selection, publication, contents, scope=scope, roots=roots, read=read, trust=trust, now=now, max_age=max_age,
        method_modules=method_modules, wire_format=_FORMAT, prefix=_CODE,
    )
    require({path for path in artifacts if path.startswith(PREFIX)} == consumed, _CODE + "_CLOSURE")
    status = ("EXTERNAL_CONDITIONAL_VARIATIONAL_TRANSPORT_AUTHENTICATED" if variational
              else "EXTERNAL_RECTANGULAR_TRANSPORT_RESULT_AUTHENTICATED")
    if include_chart_originals:
        consumed.update(publication["originals"])
    return {
        "format": VARIATIONAL_INTAKE if variational else INTAKE, "status": status,
        "task_id": publication["formal_intake"], "producer_task": publication["producer"], "scope": scope,
        "case_bindings": {
            role: {name: case[name] for name in ("originals", "references", "reference_names", "requested_target")}
            for role, case in publication["cases"].items()
        },
        "selection_sha256": adopted_digest, **checked,
        "conditional_variational_transport_authenticated": variational,
        "empirical_calibration_established": False, "whole_space_variational_transport_established": False,
    }, tuple(sorted(consumed))
