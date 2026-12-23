"""Source-driven subquestions with prepaid work and no observation access."""
from __future__ import annotations

from ...campaign.resource_ledger import ResourceLedger
from ...campaign.resources import Dispatch, Usage
from ...core.errors import VerificationError
from .ast import LanguageError
from .compiler import digest, implementation_identity
from .integer_branches import Branches, Unresolved, Work
from .question_support import need


def context(review, name):
    need(name in review._subquestions, "SUBGOAL", "select a declared evidence or distinction question")
    return digest({"format": "scicert-subgoal/1", "attempt": review.attempt.identity, "name": name,
                   "source": review._source, "inputs": review._scope["inputs"], "scope": review._scope["scope"]})


def _witness(review, work, solution, expected):
    """A satisfying potential is only a proposed assignment until the evaluator checks it."""
    work.spend(len(review._unknowns))
    if any(review._checked.input_types[k].name != "Integer" for k in review._unknowns):
        raise Unresolved("UNSUPPORTED_WITNESS_TYPE")
    values = {key: solution["witness"].get(key, 0) for key in sorted(review._unknowns)}
    failed, results = review._evaluate(values, tuple(expected), work=work)
    need(failed is None and results == tuple(expected.values()), "SUBGOAL_WITNESS",
         "the original typed program disagrees with the constructed witness")
    solution["witness"] = values


def _deduce(review, child, work, trace):
    name, parent = child["name"], child["parent"]
    work.spend()
    if child["kind"] == "compare_predictions":
        # A distinction is not evidence for one of its two explanations.
        return ("INDISTINGUISHABLE" if child["status"] == "NO_DECLARED_DISTINCTION"
                else "UNRESOLVED_DISTINCTION")
    if child["route"] != "deduction" or review._roles[parent] != "decision":
        return "NO_DEDUCTIVE_LINK"
    form = Branches(review, work, parent)
    base = [(n, True) for n in (*review._scope["assumptions"], *review._scope["constraints"])]
    feasible = form.solve(base)
    if feasible["witness"] is None:
        trace["scope"] = feasible
        return "INCONSISTENT_PREMISES"
    _witness(review, work, feasible, {})
    trace["scope"] = feasible

    # Prove P => N by ruling out P and not N on every alternative branch.
    implication = form.solve([*base, (parent, True), (name, False)])
    if implication["witness"] is not None:
        _witness(review, work, implication, {parent: True, name: False})
        trace["parent_and_not_child"] = implication
        return "LINK_COUNTEREXAMPLE"
    trace["parent_and_not_child"] = implication

    # P => N alone gives no answer about P. Require a separate refutation
    # of N under the same assumptions before excluding any parent witness.
    child_search = form.solve([*base, (name, True)])
    if child_search["witness"] is not None:
        _witness(review, work, child_search, {name: True})
        trace["child"] = child_search
        return "NECESSARY_ONLY"
    trace["child"] = child_search
    return "EXCLUDED"


def reason(review, name, *, resources, request):
    from .question_evidence import QuestionReview

    need(type(review) is QuestionReview and type(resources) is ResourceLedger and type(request) is Dispatch,
         "SUBGOAL_HOST", "select the original review and shared resource history")
    need(request.context == context(review, name) and request.attempt == review.attempt.identity
         and request.slot.target == review._source
         and not request.evidence and request.cpu_ms > 0, "SUBGOAL_DISPATCH",
         "bind the exact child and attempt, reserve compute and request no evidence")
    resources.plan.require_tool(request, "scicert.subgoals", digest(implementation_identity()))
    child = review._subquestions[name]
    parent = child["parent"]
    alternatives = ([child["left"], child["right"], "unknown"]
                    if child["kind"] == "compare_predictions" else [False, True])
    result = {"format": "scicert-subgoal-result/1", "child": name, "parent": parent,
              "remaining": alternatives, "request": request.operation, "reservation": None,
              "budget": resources.plan.identity, "steps": 0, "finding": None,
              "trace": {}, "observations": 0, "reward": None, "promotion_authorized": False}

    def investigate(ticket):
        result["reservation"] = ticket
        work = Work(request.cpu_ms)
        result["limit"] = work.limit
        try:
            return _deduce(review, child, work, result["trace"])
        except Unresolved as error:
            return str(error)
        except RecursionError:
            return "EXHAUSTED"
        except LanguageError as error:
            if error.code not in {"QUESTION_RESOURCE", "RESOURCE_LIMIT"}:
                raise
            return "EXHAUSTED"
        finally:
            result["steps"] = work.used

    def classify(status):
        if status == "EXHAUSTED":
            return "EXHAUSTED"
        return "SUCCESS" if status in {"EXCLUDED", "LINK_COUNTEREXAMPLE", "NECESSARY_ONLY"} else "NO_OP"

    try:
        status = resources.dispatch(request, investigate, classify=classify, measure=Usage)
    except VerificationError as error:
        if error.code != "RESOURCE_EXHAUSTED":
            raise
        status = "EXHAUSTED"
    result["status"] = status
    if status == "EXCLUDED":
        record = review._file(
            "necessary_exclusion", {"decision": parent, "quantifier": "exists"}, "CONTRADICT",
            {"child": name, "trace": result["trace"], "steps": result["steps"]},
            "Every branch implies the necessary condition, which contradicts the declared constraints.",
            "Only this source, integer fragment, inputs and declared assumptions are covered.",
            extra=(result["reservation"], result["budget"]),
        )
        result["finding"] = record["id"]
        if record["current_edge"] == "CONTRADICT":
            result["remaining"] = [False]
        else:
            result["status"] = record["current_edge"]
    return result
