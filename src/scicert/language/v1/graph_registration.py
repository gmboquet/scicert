"""Independent adoption and pre-issue selection of one matched revision trial.

The host supplies the original roster, the trial pin and the prior registered
subjects. These functions verify a selection, without opening observations.
The host's durable trial journal owns uniqueness across concurrent sessions.
"""
from collections.abc import Mapping
from itertools import islice

from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import require
from scicert.evidence.attestations import verify_attestation

from .assurance import _is_digest
from .compiler import digest
from .investigation_access import InvestigationInputs
from .investigation_goals import _adoption, review_adoption
from .modules import MAX_MODULES
from .scheduler import schedule_investigation


FORMAT = "scicert-graph-registration/1"
REVIEW = "scicert-graph-registration-review/1"


def _pin(body):
    return raw_digest(canonical(body))


def _dependencies(dependencies):
    require(not isinstance(dependencies, (bytes, str)), "CYCLE_DEPENDENCIES")
    originals = tuple(islice(dependencies, MAX_MODULES))
    require(len(originals) < MAX_MODULES and all(type(x) is bytes for x in originals), "CYCLE_DEPENDENCIES")
    return originals


def registration_request(source, binding, *, population, trial, dependencies=()):
    """Rebuild the adoption and select the declared design and 1-based conjunction."""
    from .graph_cycle import procedures

    require(type(binding) is str and _is_digest(trial), "CYCLE_TRIAL")
    originals = _dependencies(dependencies)
    plan = schedule_investigation(source, dependencies=originals)
    graph = plan["graph"]
    rows = {n["name"]: n for n in graph["nodes"]}
    cycle = rows.get(binding)
    require(cycle is not None and cycle["operation"] == "cycle" and "cycle" in cycle, "CYCLE_BINDING")
    fields = cycle["fields"]
    run, change, policy, design = (rows[fields[key]] for key in ("run", "change", "policy", "design"))
    require(run["fields"]["mode"] == cycle["cycle"]["mode"] == "custody", "CYCLE_CUSTODY")
    assessment = rows[change["fields"]["comparison"]]
    require(assessment["name"] == cycle["cycle"]["assessment"]
            and assessment["fields"]["goal"] == run["fields"]["goal"] == policy["fields"]["goal"]
            and design["fields"]["goal"] == policy["fields"]["goal"], "CYCLE_COMPARISON")
    designs = policy["requirements"]["designs"]
    require(design["name"] in designs, "CYCLE_DESIGN")
    options, index = designs[design["name"]]["any"], fields["route"]
    require(type(index) is int and 1 <= index <= len(options), "CYCLE_ROUTE")
    selected = options[index - 1]
    require(selected["all"] == cycle["cycle"]["conditions"] and selected["all"], "CYCLE_ROUTE")
    clocks = [rows[key].get("measurement", {}) for key in run["simulation"]["members"]
              if rows[key]["operation"] == "timeline"]
    require(len(clocks) == 1 and type(clocks[0].get("issue_utc_s")) is int
            and clocks[0]["issue_utc_s"] > 0, "CYCLE_CLOCK")

    adoption, members = _adoption(source, fields["policy"], population, originals)
    require(adoption["compilation"] == plan["compilation"] and adoption["graph"] == graph["identity"]
            and adoption["ultimate"] == policy["identity"], "CYCLE_ADOPTION")
    arms = procedures()
    require(type(arms) is dict and arms.keys() == {"baseline", "revised"}
            and all(map(_is_digest, arms.values())) and arms["baseline"] != arms["revised"],
            "CYCLE_PROCEDURES")
    statement = {
        "format": FORMAT, "trial": trial, "binding": binding, "cycle": cycle["identity"],
        "source": graph["source_sha256"], "compilation": plan["compilation"], "graph": graph["identity"],
        "comparison": graph["comparison"], "issue_utc_s": clocks[0]["issue_utc_s"],
        "dependencies": sorted(map(raw_digest, originals)), "stage": cycle["cycle"]["stage"],
        "adoption": _pin(adoption), "roster": adoption["roster"], "members": members,
        "denominator": len(members), "policy": fields["policy"], "policy_identity": adoption["policy"],
        "target": adoption["target"], "design": fields["design"], "design_identity": design["identity"],
        "route": index, "conjunction": digest(selected), "conditions": list(selected["all"]),
        "route_status": selected["status"], "run": run["identity"], "change": change["identity"],
        "assessment": assessment["identity"], "procedure": change["procedure"], "procedures": dict(arms),
        "original_site": rows[change["fields"]["site"]]["identity"],
        "work": fields["work"], "memory": fields["memory"],
    }
    require(trial not in members and trial not in arms.values()
            and trial not in {value for k, value in statement.items() if k != "trial" and _is_digest(value)},
            "CYCLE_TRIAL")
    return statement


def _identity(record):
    # Rechecking at a later clock tick or refreshing the trust snapshot does
    # not create a different trial. Both authenticated signatures remain bound.
    return _pin({"format": REVIEW, "subject": record["registered"],
                 "adoption_signature": record["adoption"]["signature"], "signature": record["signature"],
                 "reviewer": record["reviewer"], "proposer": record["proposer"],
                 "reviewer_key": record["reviewer_key"], "proposer_key": record["proposer_key"]})


def review_registration(source, binding, *, population, trial, registered, authorization,
                        adoption_registered, adoption_authorization, attachments, trust,
                        reviewer, proposer, now, max_age, dependencies=()):
    """Check both original commitments and current trust, even on a later replay."""
    originals = _dependencies(dependencies)
    statement = registration_request(source, binding, population=population, trial=trial, dependencies=originals)
    require(_is_digest(registered) and registered == _pin(statement), "CYCLE_REGISTRATION_CHANGED")
    require(type(reviewer) is str and type(proposer) is str and type(authorization) is dict
            and authorization.get("signer_id") == reviewer, "CYCLE_INDEPENDENT_REVIEW")
    adoption = review_adoption(
        source, statement["policy"], population=population, registered=adoption_registered,
        authorization=adoption_authorization, attachments=attachments, trust=trust, reviewer=reviewer,
        proposer=proposer, now=now, max_age=max_age, dependencies=originals)
    require(adoption["registration"] == statement["adoption"], "CYCLE_ADOPTION")
    issuers = trust.issuers
    withdrawn = trust.withdrawn | trust.advisories
    pins = {value for value in statement.values() if _is_digest(value)}
    pins.update(statement["procedures"].values())
    pins.update(statement["dependencies"])
    proposer_key, reviewer_key = (issuers[who]["public_key"] for who in (proposer, reviewer))
    pins.update({proposer, "issuer:" + proposer, proposer_key, "issuer-key:" + proposer_key})
    require(pins.isdisjoint(withdrawn), "CYCLE_WITHDRAWN")
    body = verify_attestation(authorization, attachments, issuers, subject=registered, purpose="risk-allocation",
                              evaluation_time=now, max_age=max_age, withdrawn=withdrawn)
    require(canonical(body) == canonical(statement), "CYCLE_SELECTION")
    issued = authorization["issued_at"]
    require(adoption["issued_at"] <= issued < statement["issue_utc_s"], "CYCLE_LATE_SELECTION",
            "Adopt the population before selecting the route and freeze both strictly before issue")
    record = {
        "format": REVIEW, "registered": registered, "trial": trial, "binding": binding, "request": statement,
        "route": statement["route"], "conditions": list(statement["conditions"]),
        "members": list(statement["members"]), "issue_utc_s": statement["issue_utc_s"],
        "reviewer": reviewer, "proposer": proposer, "reviewer_key": raw_digest(bytes.fromhex(reviewer_key)),
        "proposer_key": raw_digest(bytes.fromhex(proposer_key)), "adoption": adoption,
        "signature": authorization["signature"]["sha256"], "issued_at": issued, "reviewed_at": now,
        "trust": trust.identity(), "read_authorized": False, "component_bounds_established": False,
        "operational_skill_established": False, "improvement_established": False,
    }
    record["identity"] = _identity(record)
    require({record["identity"], record["reviewer_key"], record["proposer_key"]}.isdisjoint(withdrawn),
            "CYCLE_WITHDRAWN")
    return record


def check_opportunities(registration, inventories):
    """Join a freshly reviewed registration to its entire host population, without reads.

    No selection can be dropped on grounds of unavailability. A member with
    missing evidence remains registered and must be accounted for at issue.
    """
    request = registration["request"]
    require(registration["format"] == REVIEW and request["format"] == FORMAT
            and _pin(request) == registration["registered"] and _identity(registration) == registration["identity"]
            and all(canonical(registration[key]) == canonical(request[key]) for key in
                    ("trial", "binding", "route", "conditions", "members", "issue_utc_s"))
            and request["adoption"] == _pin(registration["adoption"]["request"]), "CYCLE_REGISTRATION_CHANGED")
    members = registration["members"]
    expected = set(members)
    require(len(members) == len(expected) == request["denominator"], "CYCLE_POPULATION")
    if isinstance(inventories, Mapping):
        require(inventories.keys() == expected, "CYCLE_POPULATION")
        items = inventories.items()
    else:
        items = ((None, item) for item in inventories)
    selected = {}
    for key, item in islice(items, len(members) + 1):
        require(type(item) is InvestigationInputs and item.identity in expected and item.identity not in selected
                and (key is None or key == item.identity), "CYCLE_POPULATION")
        require(item._graph == request["graph"] and item._compilation == request["compilation"]
                and item._cutoff == request["issue_utc_s"] and item._inventory._proposer == registration["proposer"],
                "CYCLE_OPPORTUNITY")
        selected[item.identity] = item
    require(selected.keys() == expected, "CYCLE_POPULATION")
    return {key: selected[key] for key in members}
