"""Public source, prediction and review operations for scientific studies."""
import csv
import json

from scicert.core.codec import raw_digest
from scicert.core.identity import registry_identity
from ..ast import LanguageError
from ..modules import ModuleIdentity
from ..parser import parse
from .balance import require
from .experiment import PROFILE, compare, predict

PREDICTION = "scicert-study-prediction/1"
REVIEW = "scicert-study-review/1"


def encoded(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def _base(module, role):
    from ..scientific import _unchanged_checker_build
    return {"format": role, "source_sha256": raw_digest(module.source), "module": module.name,
            "checker": _unchanged_checker_build(), "registry": registry_identity(),
            "kernel_proof_established": False, "empirical_qualification_established": False}


def _source(source):
    module = parse(source)
    ModuleIdentity.from_module(module)
    return module


def _predict(module):
    forecast, context = predict(module)
    return {**_base(module, PREDICTION), **forecast, "profile": PROFILE,
            "scope": "Continuous affine ODE with constant inputs. No observation values used."}, context


def predict_study(source):
    """Compute the prediction and its numerical certificate without a data argument."""
    try:
        return _predict(_source(source))[0]
    except LanguageError:
        raise
    except (ArithmeticError, ValueError, KeyError, TypeError, RecursionError) as error:
        raise LanguageError("STUDY_CONTRACT", str(error)) from error


def select_review(module, *, data, forecast, inputs, provider):
    """Choose the original review contract without opening observations or inputs."""
    if any(d.kind == "input" for d in module.declarations):
        from .profile_registry import method_for

        require(data is None and forecast is None, "Use only the named method inputs for this study")
        profile = method_for(module, provider=provider is not None)
        require(inputs is not None, "Supply this method's original inputs with --inputs")
        return profile
    require(inputs is None and provider is None, "Bind the model's forcings in the experiment")
    return PROFILE


def check_study(source, *, data=None, forecast=None, inputs=None, provider=None):
    """Reconstruct a prediction from the source before using any confirmation rows."""
    try:
        module = _source(source)
        if select_review(module, data=data, forecast=forecast, inputs=inputs, provider=provider) != PROFILE:
            from .bindings import evaluate

            return {**_base(module, REVIEW), **evaluate(module, inputs, provider)}
        prediction, values = _predict(module)
        if forecast is not None and encoded(prediction) != encoded(forecast):
            raise LanguageError("STUDY_FORECAST_MISMATCH", "The supplied forecast differs from recomputation")
        plan = prediction["plan"]
        require(type(data) is dict and data.keys() == {plan["data"]} and type(data[plan["data"]]) is bytes,
                "Select exactly the dataset named by the study")
        assessment = (compare(prediction, values, data) if prediction["status"] in {"VERIFIED", "NO_PASSAGE"} else
                      {"decision": "NOT_EVALUATED", "rows": []})
        outcome = assessment["decision"] if assessment["rows"] else prediction["status"]
        numerical = ("SUPPORTED" if prediction["status"] in {"VERIFIED", "NO_PASSAGE"}
                     else "INCONCLUSIVE")
        return {**_base(module, REVIEW), "status": outcome, "profile": PROFILE,
                "forecast_sha256": raw_digest(encoded(prediction)), "forecast": prediction,
                "data_sha256": raw_digest(data[plan["data"]]), "forecast_supplied": forecast is not None,
                "claims": {plan["claims"]["numerical"]: {"decision": numerical, "trials": prediction["trials"]},
                           plan["claims"]["empirical"]: assessment},
                "scope": "Only the specified model, numerical criterion and observation protocol. "
                         "Data provenance, independence, positivity and transfer are not established."}
    except LanguageError:
        raise
    except (ArithmeticError, ValueError, KeyError, TypeError, csv.Error, RecursionError) as error:
        raise LanguageError("STUDY_CONTRACT", str(error)) from error


def replay_study(source, receipt, **options):
    if type(receipt) is not dict:
        raise LanguageError("STUDY_REPLAY_MISMATCH", "Expected a saved study receipt")
    if receipt.get("format") not in (PREDICTION, REVIEW):
        raise LanguageError("STUDY_REPLAY_MISMATCH",
                            "Expected scicert-study-prediction/1 or scicert-study-review/1. "
                            "Restore the original format and use the command that produced the document.")
    if receipt.get("command") == "study":
        raise LanguageError("STUDY_REPLAY_MISMATCH",
                            "Replay a source-study plan or receipt with study --receipt and the same stage.")
    if receipt.get("format") == PREDICTION:
        require(all(value is None for value in options.values()), "Replay predictions without confirmation inputs")
        result = predict_study(source)
    else:
        result = check_study(source, **options)
    if encoded(result) != encoded(receipt):
        raise LanguageError("STUDY_REPLAY_MISMATCH", "Source, data, selections, checker or result changed")
    return result


def summary(result):
    """Compact display only. Always retain and replay the original exact values."""
    from decimal import Decimal, localcontext
    from fractions import Fraction

    def approximate(raw):
        value = Fraction(raw)
        with localcontext() as ctx:
            ctx.prec = 8
            return str(Decimal(value.numerator) / Decimal(value.denominator))

    out = {key: result[key] for key in ("profile", "module", "status", "scope")}
    claims = result.get("claims", {})
    out["claims"] = {key: row["decision"] for key, row in claims.items()}
    if result["profile"] == PROFILE:
        prediction = result.get("forecast", result)
        plan = prediction["plan"]
        out["target"] = plan["model"] + "." + plan["state"]
        if "first_passage" in prediction:
            out["first_passage"] = prediction["first_passage"]
        out["balances"] = {k: v["preserved"] for k, v in prediction["balances"].items()}
        out["trials"] = [dict(steps=row["steps"], error_upper_si_approx=approximate(row["max_error_upper_si"]))
                         for row in prediction["trials"]]
        out["observations"] = [
            dict(time_s=row["time_s"], decision=row["decision"],
                 discrepancy_si_approx=(list(map(approximate, row["discrepancy_si"]))
                                        if row["discrepancy_si"] is not None else None))
            for row in claims.get(plan["claims"]["empirical"], {}).get("rows", [])]
    return out
