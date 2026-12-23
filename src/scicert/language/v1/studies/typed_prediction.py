"""Prediction boundary for native typed models whose originals are already in the value wire format."""
from scicert.core.codec import raw_digest
from ..compiler import compile_source, decode_json, decode_value
from ..research_record import note_origin, note_originals
from . import REVIEW, _base, _source
from .balance import require
from .evidence_program import DEFAULTS, _certificate, _execute

PROFILE = "scicert-typed-study-prediction/1"


def issue(source, raw, *, proof_backend=None):
    module = _source(source)
    require(type(raw) is bytes and 0 < len(raw) <= 8_000_000 and module.declarations,
            "Supply bounded data-only original bytes")
    require(all(n.kind not in ("scientific", "foreign", "import") for n in module.declarations),
            "Use the declared study or registered external method for this scientific source")
    note_originals(source)
    note_origin("asset-origin", raw, slot="original")
    program = compile_source(source)
    values = decode_json(raw)
    require(type(values) is dict and values.keys() == program["inputs"].keys() and bool(values),
            "Match the complete set of declared original inputs. No request, receipt or labels")
    inputs = {name: decode_value(v) for name,v in values.items()}
    binding = next((d for d in module.declarations if d.kind == "let" and d["name"] == "result"), None)
    require(binding is not None, "Define result in the scientific source")
    predictions = _execute((source, program), inputs, ("result",), DEFAULTS)
    proof = _certificate((source, program), inputs, proof_backend, binding, DEFAULTS,
                         forecast=predictions["result"], originals={"original": raw_digest(raw)}, adoption=None)
    return {**_base(module, REVIEW), "command": "study", "profile": PROFILE, "status": "INCONCLUSIVE",
            "issuance": "prediction_only", "source_lines": {"result": binding.span.line},
            "original": raw_digest(raw), "forecast": predictions, "proof": proof,
            "authority": "source-conditional", "independent_improvement": False, "promotion_authorized": False}
