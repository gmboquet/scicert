"""Admit the joint regional family used by a positive compartment rollout."""

from fractions import Fraction as Q

from scicert.campaign.input_custody import CustodyJournal
from scicert.campaign.scientific_provenance import is_pin
from scicert.core.budget import Budget
from scicert.core.codec import digest, raw_digest
from scicert.core.errors import RESOURCE_CODES, VerificationError, require
from scicert.core.types import unit_type
from scicert.numerics import affine_feasibility, regional_inverse_support
from scicert.numerics.rational import format_q, rational

from .compiler import validate_compilation
from .scientific_access import scientific_asset_reader
from .scientific_antecedent_opening import open_issue_state
from .scientific_archive import _CUSTODY as ARCHIVE_OPTIONS, _CUSTODY_OPEN, _root as archive_root
from .scientific_forecast_opening import ADMITTED, ANTECEDENT_FORMAT
from .scientific_regional_inverse_review import FORMAT as REGIONAL_RECEIPT, _selected_plan, execute_regional_inverse


FORMAT = "scicert-compartment-input-family/1"
COMPLETE = "CONDITIONAL_COMPARTMENT_INPUT_FAMILY"
_CODE = "SCI_RSI_COMPARTMENT_FAMILY"
_RATE_UNIT = (0, 0, -1, 0, 0, 0, 0)
_FIT = {"training", "calibration"}
_OPEN_ARCHIVE = _CUSTODY_OPEN | {"CUSTODY_TOO_EARLY", "CUSTODY_LATE_INPUT", "CUSTODY_EXPIRED"}
_READ_FIELDS = ("plan", "selection", "access_head", "original", "at", "checked_at", "basis",
                "trust", "compilation", "node", "phase", "forecast_readiness")


def _opened(report, status, reason):
    return {"format": FORMAT, "status": status, "reason": reason, "subject": report, "input_subject": None,
            "inequalities": None, "size": None, "columns": None, "target_columns": None,
            "opening_columns": None, "rate_columns": None}


def _port_set(ports, *, nonempty=False, maximum):
    require(type(ports) in (list, tuple) and len(ports) <= maximum and (ports or not nonempty)
            and all(is_pin(port) for port in ports) and len(set(ports)) == len(ports), _CODE + "_PORT_ROSTER")
    return set(ports)


def _region_scope(artifact, model, target, target_support, issue):
    graph, experiment, inference, plan = _selected_plan(artifact)
    request = plan["request"]
    require(is_pin(model) and is_pin(target_support) and type(issue) is int
            and plan["model"] == plan["bindings"]["model"] == experiment["experiment"]["system"] == model,
            _CODE + "_MODEL")
    nodes = {row["identity"]: row for row in graph["nodes"]}
    require(nodes.get(model, {}).get("category") == "model", _CODE + "_MODEL")
    record = nodes[model]["model"]
    binding = plan["bindings"]["target"]
    scope = binding["support"]
    require(target == request["target"]["id"] == scope["entity"]
            and target_support == request["target"]["support"] == digest(scope)
            and scope["model_space_time"] == record["space_time"]
            and issue == request["target"]["opening_at_utc_s"] == scope["opening_at_utc_s"] == request["issue_utc_s"],
            _CODE + "_TARGET")
    clock = record["space_time"]["time"]
    if binding["clock_correspondence"] == "EXACT_UTC_OPENING":
        require((clock["clock"], clock["epoch"], clock["kind"]) == ("utc", "unix", "interval")
                and clock["endpoints"] in {"closed", "left_closed"}
                and rational(clock["seconds"][0]) == rational(scope["native_opening_s"]) == issue,
                _CODE + "_TARGET_CLOCK")
    return graph, experiment, inference, plan, record


def _selected_ports(plan, record, opening_ports, rate_ports):
    opening = _port_set(opening_ports, nonempty=True, maximum=24)
    rates = _port_set(rate_ports, maximum=48)
    require(opening.isdisjoint(rates), _CODE + "_PORT_ROSTER")
    quantities = {row["id"]: row for row in plan["request"]["quantities"]}
    bindings = plan["bindings"]["quantities"]
    require(bindings.keys() == quantities.keys(), _CODE + "_PORT_ROSTER")
    by_port = {binding["port"]: (name, quantities[name]) for name, binding in bindings.items()}
    require(len(by_port) == len(bindings), _CODE + "_PORT_ROSTER")
    model_ports = {row["contract_identity"]: row for row in record["ports"]}
    require(opening | rates <= model_ports.keys(), _CODE + "_PORT_ROSTER")
    if not opening | rates <= by_port.keys():
        return None
    stores = {law["storage"]: law for law in record.get("conservation", ())}
    stock_kind, stock_unit = None, None
    for port in sorted(opening | rates):
        name, quantity = by_port[port]
        declared = model_ports[port]
        unit = unit_type(quantity["unit"])
        require(declared["name"] == name and unit == unit_type(declared["unit"]["dimension"])
                and declared["support"] == bindings[name]["support"] == record["space_time"]
                and rational(quantity["prior_si"][0]) >= 0, _CODE + "_PORT_DOMAIN")
        if port in rates:
            require(quantity["kind"] == "parameter" and declared["role"] == "parameter" and unit == _RATE_UNIT,
                    _CODE + "_RATE_UNIT")
            continue
        law = stores.get(port)
        require(quantity["kind"] == "opening_state" and declared["role"] == "state" and law is not None
                and law["storage_name"] == name and law["support"] == declared["support"]
                and unit == unit_type(law["storage_unit"]["dimension"]), _CODE + "_STORAGE")
        if stock_unit is None:
            stock_kind, stock_unit = law["quantity"], unit
        require((stock_kind, stock_unit) == (law["quantity"], unit), _CODE + "_STOCK_UNIT")
    return {"opening": {name: port for port, (name, _) in by_port.items() if port in opening},
            "rates": {name: port for port, (name, _) in by_port.items() if port in rates},
            "stock_unit": list(stock_unit), "conserved_quantity": stock_kind}


def _ready_by(readiness, cutoff):
    window = readiness["latest_required_availability"]
    return (type(window) is list and len(window) == 2 and all(type(edge) is int for edge in window)
            and 0 <= window[0] <= window[1] <= cutoff)


def _fit_operands(receipt, artifact, experiment, inference, plan):
    request = plan["request"]
    inverse, subject, review = (receipt[key] for key in ("inverse", "subject", "regional_review"))
    adoption = inverse["adoption"]
    require(receipt["format"] == REGIONAL_RECEIPT and is_pin(receipt["receipt_sha256"])
            and subject["compilation"] == artifact["identity"] and subject["experiment"] == experiment["identity"]
            and subject["inference"] == inference["identity"] and subject["request"] == inverse["request"] == plan["request_sha256"]
            and inverse["format"] == regional_inverse_support.RESULT and inverse["subject"] == request["subject"]
            and inverse["status"] == receipt["status"] == "CONDITIONAL_FEASIBLE_FAMILY"
            and inverse["target"] == request["target"] and inverse["donor_subjects"] == request["donors"]
            and not inverse["missing_fit"] and receipt["held_confirmation_used"] is inverse["held_confirmation_used"] is False
            and adoption["status"] == "REOPENED_FIT_ONLY_REGIONAL_ROSTER" and type(review) is dict
            and adoption["proof"] == review["proof"] and is_pin(review["proof"]) and is_pin(review["statement"]),
            _CODE + "_REVIEW")
    fit_nodes = plan["fit_datasets"]
    reads = {row["original"]: row for row in receipt["input_reads"]}
    require(reads.keys() == fit_nodes.keys() and len(reads) == len(receipt["input_reads"]), _CODE + "_FIT_ROSTER")
    cutoff = request["fit_cutoff_utc_s"]
    target = review["target_readiness"]
    archive_cutoff = experiment["availability"]["cutoff_utc_s"]
    require(type(review["reviewed_at_utc_s"]) is int and review["reviewed_at_utc_s"] <= cutoff
            and target["node"] == plan["bindings"]["target"]["descriptor"]["dataset"]
            and target["source"] == plan["bindings"]["target"]["descriptor"]["source"]
            and target["roles"] == ["issue"] and target["signed_by_utc_s"] <= archive_cutoff
            and _ready_by(target["readiness"], archive_cutoff), _CODE + "_CUTOFF")
    nodes = {row["identity"]: row for row in artifact["scientific"]["nodes"]}
    for original, row in reads.items():
        key = fit_nodes[original]
        node = nodes[key]
        require(node["data_role"] in _FIT and set(node["effective_roles"]) <= _FIT
                and row["node"] == key and row["phase"] == "predict"
                and row["compilation"] == artifact["identity"] and row["regional_review"] == review["proof"]
                and _ready_by(row["forecast_readiness"], cutoff), _CODE + "_FIT_READ")
    return {"receipt": receipt["receipt_sha256"], "inverse": inverse["identity"], "review": review,
            "adoption": adoption, "fit_reads": [{key: row[key] for key in _READ_FIELDS} for row in reads.values()]}


def _decode_family(inverse, plan, budget):
    request = plan["request"]
    sites = [request["target"], *request["donors"]]
    quantities = request["quantities"]
    order = [{"entity": site["id"], "quantity": q["id"]} for site in sites for q in quantities]
    require(inverse["latent_order"] == order, _CODE + "_COLUMN_ORDER")
    columns = []
    for site in sites:
        for q in quantities:
            name = q["id"]
            column = {"entity": site["id"], "support": site["support"], "descriptor": site["descriptor_original"],
                      "fit_original": site.get("fit_original"), "quantity": name, "kind": q["kind"], "unit": q["unit"],
                      "model_port": plan["bindings"]["quantities"][name]["port"] if "fit_original" not in site else None}
            columns.append({**column, "identity": digest({"regional_request": plan["request_sha256"], **column})})
    size = len(columns)
    wire_rows = inverse["joint_inequalities"]
    require(type(wire_rows) is list and 0 < size <= 256 and wire_rows
            and (len(wire_rows) + 1) * (size + 1) <= budget.limits.nodes, "RESOURCE_LIMIT")
    rows = []
    for row in wire_rows:
        require(type(row) is dict and row.keys() == {"nonzero_coefficients", "upper_si", "origin"},
                _CODE + "_ROW")
        budget.tick(size)
        vector, previous = [Q(0)] * size, -1
        for item in row["nonzero_coefficients"]:
            require(type(item) is list and len(item) == 2 and type(item[0]) is int and previous < item[0] < size,
                    _CODE + "_COLUMN_INDEX")
            previous, encoded = item
            coefficient = budget.fraction(rational(encoded))
            require(coefficient != 0, _CODE + "_ROW")
            vector[previous] = coefficient
        rows.append((tuple(vector), budget.fraction(rational(row["upper_si"]))))
    return rows, columns, list(wire_rows)


def _opening_plan(graph, experiment, model, issue, record, ports, custody):
    row, nodes = archive_root(graph)
    request = row["archive"]
    require(row["identity"] == experiment["identity"] and request["issue_utc_s"] == issue
            and request["cutoff_utc_s"] == experiment["availability"]["cutoff_utc_s"], _CODE + "_ARCHIVE_SCOPE")
    enrolled = request.get("opening_state")
    if enrolled is None:
        return None
    require(enrolled.get("format") == ANTECEDENT_FORMAT, _CODE + "_OPENING_ROUTE")
    contract = enrolled["contract"]
    world = record["space_time"]
    require(contract["model_sha256"] == enrolled["request"]["model"] == model
            and contract["model_clock"] == world["time"] and contract["opening_utc_s"] == issue
            and enrolled["request"]["issue_utc_s"] == issue
            and enrolled["request"]["cutoff_utc_s"] == request["cutoff_utc_s"], _CODE + "_OPENING_SCOPE")
    for name, port in ports["opening"].items():
        selected = contract["states"].get(name, {})
        require(selected.get("port_sha256") == port and selected.get("dimension") == ports["stock_unit"]
                and selected.get("frame") == world["frame"] and selected.get("space") == world["space"],
                _CODE + "_OPENING_PORT")
    allowed = ARCHIVE_OPTIONS | ({"vintage_snapshot"} if "revision_policy" in request else set())
    require(type(custody) is dict and ARCHIVE_OPTIONS <= custody.keys() <= allowed, _CODE + "_ARCHIVE_CUSTODY")
    if "revision_policy" in request and custody.get("vintage_snapshot") is None:
        return None
    return request, enrolled, nodes


def _antecedent(source, artifact, experiment, archive, custody, dependencies):
    request, enrollment, nodes = archive
    access = custody["access"]
    journal = access["journal"]
    require(type(journal) is CustodyJournal, _CODE + "_ARCHIVE_CUSTODY")
    if journal.snapshot()[0] != access["expected_head"]:
        return None, {"reason": "STALE_ARCHIVE_ADOPTION_HEAD"}
    reads = []
    try:
        adopted = scientific_asset_reader(source, artifact, dependencies=dependencies, phase="predict",
                                          root=experiment["identity"], **custody)

        def reader(identity):
            require(identity in enrollment["datasets"], _CODE + "_OPENING_READ")
            raw, evidence = adopted(identity)
            reads.append({key: evidence[key] for key in _READ_FIELDS})
            return raw, evidence

        opened = open_issue_state(reader, enrollment, nodes, cutoff=request["cutoff_utc_s"],
                                  trust=access["trust"], author=custody["author"])
    except VerificationError as error:
        if error.code not in _OPEN_ARCHIVE:
            raise
        return None, {"reason": error.code, "reads": reads}
    operand = {"receipt": opened["receipt_sha256"], "contract": opened["contract_sha256"],
               "request": enrollment["request_sha256"], "archive_request": digest(request),
               "mode": enrollment["request"]["mode"],
               "model": opened["model_sha256"], "vintage_snapshot": getattr(adopted, "snapshot_sha256", None),
               "issue_utc_s": opened["opening_utc_s"], "ready": opened["forecast_ready_utc_s"],
               "reads": reads}
    if opened["status"] != ADMITTED:
        return None, {**operand, "reason": opened["status"]}
    require(opened["model_sha256"] == enrollment["contract"]["model_sha256"]
            and opened["model_clock"] == enrollment["contract"]["model_clock"]
            and opened["opening_utc_s"] == request["issue_utc_s"]
            and opened["contract_sha256"] == enrollment["contract_sha256"]
            and not opened["missing_states"] and opened["solver_initialization"] == "OPEN"
            and _ready_by({"latest_required_availability": operand["ready"]}, request["cutoff_utc_s"])
            and set(opened["bounds_si"]) == enrollment["contract"]["states"].keys(), _CODE + "_OPENING_RECEIPT")
    return opened["bounds_si"], operand


def _intersect(rows, wire_rows, columns, target_columns, target, ports, bounds, operand, budget):
    size = len(columns)
    for name, port in ports["opening"].items():
        index = target_columns[target, port]
        lower, upper = (budget.fraction(rational(value)) for value in bounds[name])
        require(0 <= lower <= upper, _CODE + "_OPENING_BAND")
        for sign, endpoint, side in ((1, upper, "upper"), (-1, -lower, "lower")):
            budget.tick(size)
            vector = tuple(Q(sign if j == index else 0) for j in range(size))
            rows.append((vector, endpoint))
            wire_rows.append({"nonzero_coefficients": [[index, format_q(Q(sign))]], "upper_si": format_q(endpoint),
                              "origin": {"kind": "antecedent_opening_intersection", "side": side,
                                         "receipt": operand["receipt"], "column": columns[index]["identity"]}})
    return affine_feasibility.solve(rows, size, budget=budget)


def _operands_live(custody, reads, identities):
    access = custody["access"]
    trust = access["trust"]
    now = access["clock"]()
    _, _, withdrawn = access["journal"].snapshot()
    basis = set(identities)
    for read in reads:
        ready = read["forecast_readiness"]
        basis.update({read["original"], read["selection"], read["node"], ready["source"], *read["basis"], *ready["evidence"]})
    require(trust.fresh(now, access["max_age"]) and all(read["checked_at"] <= now for read in reads)
            and basis.isdisjoint(trust.withdrawn | trust.advisories | withdrawn), _CODE + "_OPERANDS_WITHDRAWN")


def admit_compartment_family(source, artifact, *, model, target, target_support, issue_utc_s, opening_ports,
                             rate_ports, regional_custody=None, archive_custody=None, require_antecedent=False,
                             dependencies=(), budget=None):
    """Return exact kernel operands from live predictive custody and the selected compilation.

    Port selectors are compiled model port contract identities. The returned
    target columns and dense Fraction rows are runtime objects for rollout.
    The hashable subject describes both authorization paths and all LP rows.
    """
    require(type(require_antecedent) is bool, _CODE + "_OPENING_ROUTE")
    budget = Budget() if budget is None else budget
    artifact = validate_compilation(source, artifact, dependencies)
    graph, experiment, inference, plan, record = _region_scope(artifact, model, target, target_support, issue_utc_s)
    report = {"compilation": artifact["identity"], "source": raw_digest(source), "experiment": experiment["identity"],
              "inference": inference["identity"], "regional_plan": plan["identity"], "request": plan["request_sha256"],
              "model": model, "target": target, "target_support": target_support, "issue_utc_s": issue_utc_s,
              "fit_cutoff_utc_s": plan["request"]["fit_cutoff_utc_s"], "regional": None, "antecedent": None,
              "field_transfer_established": False, "forecast_established": False}
    if plan["bindings"]["target"]["clock_correspondence"] != "EXACT_UTC_OPENING":
        return _opened(report, "OPEN_COMPARTMENT_FAMILY", "REGIONAL_TARGET_CLOCK_OPEN")
    ports = _selected_ports(plan, record, opening_ports, rate_ports)
    if ports is None:
        return _opened(report, "OPEN_COMPARTMENT_FAMILY", "REGIONAL_PORT_COORDINATE_ABSENT")
    if regional_custody is None:
        return _opened(report, "OPEN_COMPARTMENT_FAMILY", "REGIONAL_CUSTODY_ABSENT")
    require(type(regional_custody) is dict, _CODE + "_REGIONAL_CUSTODY")
    if "revision_policy" in experiment.get("archive", {}) and regional_custody.get("vintage_snapshot") is None:
        return _opened(report, "OPEN_COMPARTMENT_FAMILY", "REGIONAL_PREDICTION_VINTAGE_ABSENT")
    archive = None
    if require_antecedent or archive_custody is not None:
        if archive_custody is None or experiment.get("archive") is None:
            return _opened(report, "OPEN_COMPARTMENT_ANTECEDENT", "ANTECEDENT_CUSTODY_OR_ENROLLMENT_ABSENT")
        archive = _opening_plan(graph, experiment, model, issue_utc_s, record, ports, archive_custody)
        if archive is None:
            return _opened(report, "OPEN_COMPARTMENT_ANTECEDENT", "ANTECEDENT_ENROLLMENT_OR_VINTAGE_ABSENT")
    execution = execute_regional_inverse(source, artifact, custody=regional_custody, dependencies=dependencies)
    if execution["status"] != "CONDITIONAL_FEASIBLE_FAMILY":
        report["regional"] = {"receipt": execution["receipt_sha256"], "status": execution["status"],
                              "reads": execution["input_reads"]}
        return _opened(report, "OPEN_COMPARTMENT_FAMILY", execution["status"])
    report["regional"] = _fit_operands(execution, artifact, experiment, inference, plan)
    try:
        rows, columns, wire_rows = _decode_family(execution["inverse"], plan, budget)
        target_columns = {(target, column["model_port"]): i for i, column in enumerate(columns)
                          if column["entity"] == target}
        if archive is not None:
            bounds, operand = _antecedent(source, artifact, experiment, archive, archive_custody, dependencies)
            report["antecedent"] = operand
            if bounds is None:
                return _opened(report, "OPEN_COMPARTMENT_ANTECEDENT", operand["reason"])
            feasibility = _intersect(rows, wire_rows, columns, target_columns, target, ports, bounds, operand, budget)
            if "multipliers" in feasibility:
                report.update(inequalities=wire_rows, columns=columns, infeasibility={
                    "multipliers": list(map(format_q, feasibility["multipliers"]))})
                return _opened(report, "OPEN_COMPARTMENT_INCOMPATIBLE_OPENING", "JOINT_INTERSECTION_INFEASIBLE")
    except VerificationError as error:
        if error.code not in RESOURCE_CODES:
            raise
        return _opened(report, "OPEN_COMPARTMENT_FAMILY_BUDGET", error.code)
    if archive is not None:
        _operands_live(archive_custody, report["antecedent"]["reads"],
                       (report["antecedent"]["contract"], report["antecedent"]["request"]))
        _operands_live(regional_custody, report["regional"]["fit_reads"],
                       (report["regional"]["review"]["proof"], report["regional"]["review"]["statement"],
                        plan["identity"], plan["request_sha256"], *plan["configuration_datasets"]))
    subject = {**report, "ports": ports, "columns": columns, "inequalities": wire_rows}
    return {"format": FORMAT, "status": COMPLETE, "reason": None, "subject": subject,
            "input_subject": digest(subject), "inequalities": tuple(rows), "size": len(columns),
            "columns": tuple(columns), "target_columns": target_columns,
            "opening_columns": {name: target_columns[target, port] for name, port in ports["opening"].items()},
            "rate_columns": {name: target_columns[target, port] for name, port in ports["rates"].items()}}
