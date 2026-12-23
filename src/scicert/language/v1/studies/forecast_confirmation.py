"""Pure dispatch for the two native prospective flood readouts.

An authorized scorer may use this adapter after its one-use reader opens the
exact enrolled reference. The adapter has no access to a file or release.
"""

from scicert.core.codec import canonical, raw_digest
from ..compiler import decode_value, encode_value
from ..runtime import EnumValue, RecordValue
from . import _source
from . import forecast
from .balance import require
from .forecast_campaign import contract
from .forecast_model import compile_model
from .forecast_regional import _invoke, _prefix
from .source_plan import _model

FORMAT = "scicert-source-flood-confirmation-readouts/1"
PUBLIC_INPUTS = {"pair", "selection", "spec", "trained", "control_fit", "primary", "control"}
REFERENCE_INPUTS = {"reference", "measured"}
SECONDARY_INPUTS = {"original", "original_benchmark", "spatial"}
PUBLIC_TYPES = {
    "pair": "PairedRosters", "selection": "CommittedSlot", "spec": "TransferDesign",
    "trained": "FitPartition", "control_fit": "FitPartition", "primary": "ForecastIssue",
    "control": "OperationalBenchmark",
}


def _record(value, name):
    require(type(value) is RecordValue and value.name == name, "Expected the exact native " + name + " record")
    return value.fields


def _values(rows, expected):
    require(type(rows) is dict and rows.keys() == expected, "Unexpected native confirmation input roster")
    return {name: decode_value(value) for name, value in rows.items()}


class ProspectiveReadouts:
    """Retain one source-owned pure evaluator outside the exposure authority."""

    def __init__(self, source, *, expected_source_sha256):
        require(type(source) is bytes and raw_digest(source) == expected_source_sha256,
                "Native confirmation source differs from the adopted original")
        module = _source(source)
        profile, body, _, study = _model(module)
        require(profile == forecast.PROFILE and study is module.declarations[-1],
                "Use a source-owned catchment forecast campaign")
        nodes = [member["value"] for member in study["members"]
                 if member.kind == "property" and member["name"] == "campaign"]
        require(len(nodes) == 1, "Declare one exact native forecast campaign")
        model = compile_model(body)
        campaign = contract(nodes[0], model)
        self.source_sha256 = expected_source_sha256
        self.model_source_sha256 = model.source_sha256
        self._static = _prefix(model)
        self._bindings = {name: campaign[name] for name in ("reserved_rosters", "future_pair", "secondary_readouts")}

    def check_roster(self, pair):
        """Evaluate the declared roster without receiving any forecasts or outcomes."""
        value = decode_value(pair)
        _record(value, "PairedRosters")
        result = _invoke(self._static, self._bindings["reserved_rosters"], pair=value)
        require(type(result) is EnumValue and result.enum_name == "RosterStatus", "Expected native roster disposition")
        return {"format": FORMAT + "/roster", "source_sha256": self.source_sha256,
                "public_roster_sha256": raw_digest(canonical(pair)), "status": result.case,
                "binding": self._bindings["reserved_rosters"],
                "independent_release_authorized": False}

    def compare(self, public, held, *, secondary=None):
        """Run the frozen paired comparison, then use only its outputs for secondary scoring."""
        arguments = _values(public, PUBLIC_INPUTS)
        for name, typename in PUBLIC_TYPES.items():
            _record(arguments[name], typename)
        roster = self.check_roster(public["pair"])
        output = {
            "format": FORMAT, "source_sha256": self.source_sha256, "model_source_sha256": self.model_source_sha256,
            "bindings": dict(self._bindings), "scope": "conditional_native_source_readouts", "independent_confirmation_established": False,
            "public_operands_sha256": raw_digest(canonical(public)), "roster": roster,
            "paired": None, "secondary": None, "paired_status": "OPEN_ROSTER_REFUSED",
            "secondary_status": "OPEN_PAIRED_COMPARISON",
        }
        if roster["status"] != "ReadyForIndependentCustody":
            return output

        reference = _values(held, REFERENCE_INPUTS)
        _record(reference["reference"], "HeldEvent")
        measured = reference["measured"]
        require(type(measured) is EnumValue and measured.enum_name == "MagnitudeEvidence",
                "Use released magnitude evidence or the declared missing variant")
        paired = _invoke(self._static, self._bindings["future_pair"], **arguments, **reference)
        require(type(paired) is EnumValue and paired.enum_name == "RegistrationResult", "Expected native paired readout")
        output.update(paired=encode_value(paired), paired_status=paired.case,
                      held_operands_sha256=raw_digest(canonical(held)))
        if paired.case != "Compared":
            return output
        if secondary is None or measured.case == "Missing":
            return {**output, "secondary_status": "OPEN_NO_SECONDARY_SELECTION" if secondary is None
                    else "OPEN_MISSING_STORM_MAGNITUDE"}

        paired_record = _record(paired.values[0], "PairedResult")
        require(paired_record["scope"] == arguments["selection"], "Paired outcome changed its registered slot")
        magnitude = _record(measured.values[0], "MagnitudeRelease")["measured"]
        additional = _values(secondary, SECONDARY_INPUTS)
        result = _invoke(
            self._static, self._bindings["secondary_readouts"], spec=arguments["spec"], cohort=arguments["trained"],
            target=arguments["selection"].fields["target"], primary=arguments["primary"], held=reference["reference"],
            control=arguments["control"], readout=paired_record["primary"], alternative=paired_record["benchmark"],
            measured=magnitude, **additional,
        )
        require(type(result) is EnumValue and result.enum_name == "TransferOutcome", "Expected native secondary readouts")
        return {**output, "secondary": encode_value(result), "secondary_status": result.case,
                "secondary_operands_sha256": raw_digest(canonical(secondary))}
