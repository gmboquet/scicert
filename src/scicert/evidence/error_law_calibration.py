"""Calibrate a fixed finite joint error law from separately registered physical trials.

A calibration trial is one original paired model forecast, state reference,
raw analog signal and ideal-signal reference. Differences are computed in
reference units before matching complete joint atoms. Inexact metrology and
unavailable readings remain in the denominator. No unlisted error vector is
assumed impossible. The simultaneous lower confidence bounds therefore bound
total variation even for a partly continuous true error law.
"""
from collections import Counter, defaultdict
from collections.abc import Mapping
from fractions import Fraction

from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.core.measures import unit
from scicert.numerics.binomial import lower_binomial_probability as _lower_mass
from . import nonlinear_observation as nonlinear
from . import vector_observations as vec


REQUEST = "scicert-calibrated-nonlinear-observation/1"
PLAN = "scicert-finite-error-law-calibration-plan/1"
REGISTER = "scicert-paired-error-trial-register/1"
MASK_PLAN = "scicert-finite-error-law-calibration-plan/2"
MASK_REGISTER = "scicert-paired-error-trial-register/2"
STREAM = "scicert-paired-error-measurements/1"
METHOD = "simultaneous-binomial-lower-overlap-original-paired-increments/v1"
ROLES = ("forecast", "state_reference", "analog", "ideal_reference")
PINS = ("observation_request", "calibration_plan", "trial_register", "joint_law")


def _catalogue(law, operator):
    scales = [unit(c["unit"])[1] for c in operator["inputs"]+operator["outputs"]]
    atoms = defaultdict(Fraction)
    for row in law["atoms"]:
        increments = row["model_error"] + row["measurement_error"]
        atom = tuple(scale*vec._number(v) for v,scale in zip(increments,scales,strict=True))
        atoms[atom] += vec._number(row["weight"])
    return atoms


def _protected_families(rows, observation, study, operator, law, calibration_fit, get):
    measured = get(study["observations"])
    run = get(study["run"])
    training = set(run["fit_inputs"]) | set(operator["fit_inputs"]) | set(law["estimation_inputs"]) | set(calibration_fit)
    if study["format"] == nonlinear.REPORTING_REQUEST:
        training.update(get(study["reporting_kernel"])["estimation_inputs"])
    heldout = {study["observations"], *measured["upstream"]}
    require(heldout.isdisjoint(training), "ERROR_CALIBRATION_SOURCE_OVERLAP")
    inventory = {key:"validation" for key in heldout} | {key:"fit" for key in training}
    require(type(rows) is list and len(rows) == len(inventory), "ERROR_CALIBRATION_SOURCE_INVENTORY")
    assigned, families = set(), {"fit":set(), "validation":set()}
    for row in rows:
        vec._fields(row, ("source","partition","families"), "ERROR_CALIBRATION_SOURCE_INVENTORY")
        key = row["source"]
        vec._digest(key)
        require(type(row["partition"]) is str and key in inventory and key not in assigned and
                row["partition"] == inventory[key], "ERROR_CALIBRATION_SOURCE_INVENTORY")
        assigned.add(key)
        group = vec._fit_inputs(row["families"])
        require(bool(group), "ERROR_CALIBRATION_FAMILY")
        families[row["partition"]].update(group)
    require(families["fit"].isdisjoint(families["validation"]), "ERROR_CALIBRATION_FAMILY_OVERLAP")
    return set(observation["originals"]) | set(inventory), families["fit"] | families["validation"]


def _roster(plan, forbidden_families, original, *, minimum=1):
    roster, families = {}, set()
    for row in nonlinear._rows(plan["trials"],minimum,1024):
        vec._fields(row, ("trial","family","time_shift_s"), "ERROR_CALIBRATION_ROSTER")
        key, family = row["trial"], row["family"]
        vec._label(key)
        original(family)
        shift = vec._number(row["time_shift_s"])
        require(key not in roster and family not in forbidden_families and family not in families,
                "ERROR_CALIBRATION_FAMILY_OVERLAP")
        families.add(family)
        roster[key] = (family, shift)
    return roster


def _stream(doc, role, roster, channels, plan):
    vec._fields(doc, ("format","role","regime","model","configuration","operator","acquisition","method","channels","trials","upstream"),
                "ERROR_CALIBRATION_STREAM")
    declaration = plan["methods"][role]
    require(doc["format"] == STREAM and doc["role"] == role
            and all(doc[k] == plan[k] for k in ("regime","model","configuration","operator"))
            and all(doc[k] == declaration[k] for k in ("method","acquisition")), "ERROR_CALIBRATION_STREAM_BINDING")
    charts = []
    for row,channel in zip(nonlinear._rows(doc["channels"],len(channels),len(channels)),channels,strict=True):
        vec._fields(row, nonlinear.CHANNEL, "ERROR_CALIBRATION_CHANNEL")
        require(all(vec._same(row[k],channel[k]) for k in ("id","quantity","support")), "ERROR_CALIBRATION_SUPPORT")
        ty,scale,offset = unit(row["unit"])
        require(ty == unit(channel["unit"])[0], "ERROR_CALIBRATION_CHART")
        charts.append((scale,offset))
    values = {}
    for row in nonlinear._rows(doc["trials"],len(roster),len(roster)):
        vec._fields(row, ("trial","family","time_shift_s","values"), "ERROR_CALIBRATION_STREAM_ROW")
        key = row["trial"]
        require(type(key) is str and key in roster and key not in values and
                (row["family"],vec._number(row["time_shift_s"])) == roster[key], "ERROR_CALIBRATION_TRIAL_BINDING")
        samples = []
        for pair,(scale,offset) in zip(nonlinear._rows(row["values"],len(charts),len(charts)),charts,strict=True):
            if pair is None:
                samples.append(None)
            else:
                vec._span(pair)
                samples.append(tuple(scale*vec._number(v)+offset for v in pair))
        values[key] = samples
    return values


def _residuals(reference, baseline):
    return [None if a is None or b is None else (a[0]-b[1],a[1]-b[0]) for a,b in zip(reference,baseline,strict=True)]


def _classify(roster, streams, atoms):
    hits, details = Counter(), {}
    for trial in roster:
        error = (_residuals(streams["state_reference"][trial], streams["forecast"][trial])
                 + _residuals(streams["analog"][trial], streams["ideal_reference"][trial]))
        if all(pair is not None and pair[0] == pair[1] for pair in error):
            point = tuple(pair[0] for pair in error)
            if point in atoms:
                hits[point] += 1
                disposition = "CERTAIN_NOMINAL_ATOM"
            else:
                disposition = "OUTSIDE_NOMINAL_SUPPORT"
        elif all(any(pair is not None and not pair[0] <= v <= pair[1] for pair,v in zip(error,atom,strict=True)) for atom in atoms):
            disposition = "OUTSIDE_NOMINAL_SUPPORT"
        else:
            # A box containing only one *listed* atom can still contain unseen mass.
            disposition = "UNRESOLVED_METROLOGY"
        details[trial] = {"family":roster[trial][0], "disposition":disposition,
                          "signed_reference_error": [None if e is None else list(map(nonlinear._wire,e)) for e in error]}
    return hits, details


def _ideal_consistency(roster, streams, inputs, outputs):
    """Outer feasibility of a common physical transfer discrepancy over original reference intervals."""
    lo, hi = Fraction(-1), Fraction(1)
    uncertified_domain = False
    for trial in roster:
        centred = []
        for state, (_,_,anchor,domain) in zip(streams["state_reference"][trial],inputs,strict=True):
            if state is None or not (domain[0] <= state[0] <= state[1] <= domain[1]):
                uncertified_domain = True
            a,b = domain if state is None else (max(state[0],domain[0]),min(state[1],domain[1]))
            if a > b:
                return "REFERENCE_STATE_OUTSIDE_CALIBRATION_DOMAIN", None
            centred.append((a-anchor,b-anchor))
        for ideal, (_,_,intercept,loading,terms) in zip(streams["ideal_reference"][trial],outputs,strict=True):
            if ideal is None:
                continue
            lower = upper = intercept
            for factors,gain in terms.items():
                a,b = centred[factors[0]]
                if len(factors) == 2:
                    c,d = centred[factors[1]]
                    products = (a*c,a*d,b*c,b*d)
                    a,b = min(products),max(products)
                    if factors[0] == factors[1]:
                        a = max(a,Fraction())
                lower += min(gain*a,gain*b)
                upper += max(gain*a,gain*b)
            a,b = ideal[0]-upper, ideal[1]-lower
            if loading:
                ends = sorted((a/loading,b/loading))
                lo, hi = max(lo,ends[0]), min(hi,ends[1])
            elif not a <= 0 <= b:
                return "IDEAL_REFERENCE_CONTRADICTS_REGISTERED_TRANSFER", None
            if lo > hi:
                return "IDEAL_REFERENCE_CONTRADICTS_REGISTERED_TRANSFER", None
    return ("REFERENCE_DOMAIN_UNRESOLVED" if uncertified_domain else "NO_ENCLOSED_REFERENCE_CONTRADICTION"), (lo,hi)


def evaluate(request, *, adopted_digest, attachments):
    require(type(request) is bytes and raw_digest(request) == adopted_digest and isinstance(attachments,Mapping),
            "ERROR_CALIBRATION_REQUEST")
    q = decode(request,vec.LIMITS)
    vec._fields(q, ("format", *PINS, "regime","risk"), "ERROR_CALIBRATION_REQUEST")
    require(q["format"] == REQUEST, "ERROR_CALIBRATION_REQUEST")
    vec._label(q["regime"])
    seen = set()
    def original(key):
        vec._digest(key)
        raw = attachments.get(key)
        require(type(raw) is bytes and 0 < len(raw) <= 16_000_000 and raw_digest(raw) == key, "ERROR_CALIBRATION_ORIGINAL")
        seen.add(key)
        return raw
    def doc(key):
        return decode(original(key),vec.LIMITS)

    obs_raw = original(q["observation_request"])
    observation = nonlinear.evaluate(obs_raw,adopted_digest=q["observation_request"],attachments=attachments)
    study, plan, register = decode(obs_raw,vec.LIMITS), doc(q["calibration_plan"]), doc(q["trial_register"])
    require(q["joint_law"] == study["joint_law"] and q["risk"] == study["risk"], "ERROR_CALIBRATION_OBSERVATION_BINDING")
    seen.update(observation["originals"])
    operator, law = doc(study["operator"]), doc(q["joint_law"])
    empirical_mask = type(plan) is dict and plan.get("format") == MASK_PLAN
    mask_field = "reporting_calibration_plan" if empirical_mask else "reporting_kernel_tv_allowance"
    vec._fields(plan, ("format","method","regime","case","model","configuration","operator","joint_law","calibration_risk",
                       "dyadic_bits",mask_field,"methods","trials"), "ERROR_CALIBRATION_PLAN")
    require(plan["format"] in (PLAN,MASK_PLAN) and plan["method"] == METHOD and plan["regime"] == q["regime"]
            and all(plan[k] == study[k] for k in ("case","model","configuration","operator","joint_law")),
            "ERROR_CALIBRATION_PLAN_BINDING")
    risk = vec._number(study["risk"])
    beta, bits = vec._number(plan["calibration_risk"]), plan["dyadic_bits"]
    require(0 < beta < 1 and type(bits) is int and 1 <= bits <= 32, "ERROR_CALIBRATION_PRECISION")
    kernel = plan.get("reporting_kernel_tv_allowance")
    kernel = None if kernel is None else vec._number(kernel)
    require(kernel is None or 0 <= kernel <= 1, "ERROR_CALIBRATION_REPORTING_ALLOWANCE")
    if study["format"] == nonlinear.REQUEST:
        require(kernel == 0, "ERROR_CALIBRATION_DETERMINISTIC_REPORTING")
    fields = ("format","calibration_plan","observation_request","regime","streams","forecast_run","protected_sources")
    vec._fields(register, (*fields,"reporting_trial_register") if empirical_mask else fields, "ERROR_CALIBRATION_REGISTER")
    require(register["format"] == (MASK_REGISTER if empirical_mask else REGISTER) and register["calibration_plan"] == q["calibration_plan"]
            and register["observation_request"] == q["observation_request"] and register["regime"] == plan["regime"],
            "ERROR_CALIBRATION_REGISTER_BINDING")
    vec._fields(plan["methods"], ROLES, "ERROR_CALIBRATION_ROLE_INVENTORY")
    vec._fields(register["streams"], ROLES, "ERROR_CALIBRATION_ROLE_INVENTORY")
    for declaration in plan["methods"].values():
        vec._fields(declaration, ("acquisition","method"), "ERROR_CALIBRATION_METHOD")
        for key in ("acquisition","method"):
            vec._label(declaration[key])
    methods = plan["methods"]
    measured = {methods[r]["acquisition"] for r in ("forecast","analog")}
    references = {methods[r]["acquisition"] for r in ("state_reference","ideal_reference")}
    require(len(measured) == 2 and measured.isdisjoint(references) and study["acquisition"] not in measured|references,
            "ERROR_CALIBRATION_ORIGINAL_ROLE_REUSE")
    run = doc(register["forecast_run"])
    vec._fields(run, ("format","case","run_id","model","configuration","prediction_digest","fit_inputs"), "ERROR_CALIBRATION_FORECAST_RUN")
    require(run["format"] == vec.RUN and run["run_id"] == methods["forecast"]["acquisition"]
            and all(run[k] == plan[k] for k in ("case","model","configuration"))
            and run["prediction_digest"] == register["streams"]["forecast"], "ERROR_CALIBRATION_FORECAST_RUN")
    calibration_fit = vec._fit_inputs(run["fit_inputs"])
    for key in calibration_fit:
        original(key)
    forbidden, protected = _protected_families(register["protected_sources"],observation,study,operator,law,calibration_fit,doc)
    for family in protected:
        original(family)
    roster = _roster(plan,protected|forbidden,original)
    streams = {}
    occupied = forbidden | protected | {q[k] for k in PINS} | {register["forecast_run"]} | {f for f,_ in roster.values()}
    origins = {}
    for role,key in register["streams"].items():
        material = doc(key)
        channels = operator["inputs" if role in ("forecast","state_reference") else "outputs"]
        streams[role] = _stream(material,role,roster,channels,plan)
        upstream = vec._fit_inputs(material["upstream"])
        require(key not in upstream and occupied.isdisjoint([key,*upstream]), "ERROR_CALIBRATION_SOURCE_OVERLAP")
        for item in upstream:
            original(item)
        origins[role] = {key,*upstream}
    require(origins["forecast"].isdisjoint(origins["analog"]) and (origins["forecast"] | origins["analog"]).isdisjoint(
            origins["state_reference"] | origins["ideal_reference"]), "ERROR_CALIBRATION_SOURCE_OVERLAP")
    nominal = _catalogue(law,operator)
    hits, details = _classify(roster,streams,nominal)
    per_atom = beta / len(nominal)
    mask_report = None
    if empirical_mask:
        from . import mask_law_calibration
        kernel, per_atom, mask_report = mask_law_calibration.calibrate(
            plan["reporting_calibration_plan"], register["reporting_trial_register"], study=study, operator=operator,
            regime=q["regime"], forbidden=occupied.union(*origins.values()), error_acquisitions=measured|references,
            analogue_atoms=len(nominal), total_risk=beta, bits=bits, original=original, doc=doc)
    lower = {k:_lower_mass(len(roster),k,per_atom,bits) for k in set(hits.values()) | {0}}
    bound = 1 - sum(min(mass,lower[hits[atom]]) for atom,mass in nominal.items())
    transfer, nuisance = _ideal_consistency(roster, streams, *nonlinear._operator(operator,study["case"],original))
    contradicted = transfer in ("IDEAL_REFERENCE_CONTRADICTS_REGISTERED_TRANSFER","REFERENCE_STATE_OUTSIDE_CALIBRATION_DOMAIN")
    joint_bound = min(Fraction(1), bound+kernel) if kernel is not None and not contradicted else None
    declared = vec._number(law["total_variation_allowance"])
    p = None
    if contradicted:
        status = transfer
    elif joint_bound is None:
        status = "REPORTING_KERNEL_ALLOWANCE_UNRESOLVED"
    elif observation["finite_law_tail_range"] is None:
        status = "NO_OBSERVATION_TEST"
    else:
        tail = Fraction(observation["finite_law_tail_range"][1])
        # On the simultaneous coverage event the true fixed TV distance is
        # at most joint_bound. The chance of rejection is then bounded by
        # the ordinary observation-test risk plus the coverage failure beta.
        p = min(Fraction(1),tail + joint_bound + beta)
        status = "INCOMPATIBLE_AT_OVERALL_RISK" if p <= risk else "NOT_REJECTED_AT_OVERALL_RISK"
    result = {
        "format":"scicert-calibrated-nonlinear-observation-result/1", "request":adopted_digest, "originals":sorted(seen),
        "method":METHOD,"status":status,"regime":plan["regime"],"observation_request":q["observation_request"],
        "calibration_forecast_run":register["forecast_run"],"calibration_run_execution_independently_verified":False,
        "operator":study["operator"],"joint_law":q["joint_law"],"trial_count":len(roster),"trials":details,
        "order":observation["joint_error_moments"]["order"],"reference_dimensions":observation["joint_error_moments"]["reference_dimensions"],
        "atom_bounds":[{"reference_error":list(map(nonlinear._wire,atom)), "nominal_mass":nonlinear._wire(mass),
                        "certain_trials":hits[atom],"simultaneous_mass_lower":nonlinear._wire(lower[hits[atom]])}
                       for atom,mass in sorted(nominal.items())],
        "calibration_risk":plan["calibration_risk"],"per_atom_risk":nonlinear._wire(per_atom),"dyadic_bits":bits,
        "error_law_tv_upper":nonlinear._wire(bound),"reporting_kernel_tv_allowance":None if kernel is None else nonlinear._wire(kernel),
        "full_report_tv_upper":None if joint_bound is None else nonlinear._wire(joint_bound),
        "declared_tv_allowance":law["total_variation_allowance"],
        "declared_allowance_supported":None if joint_bound is None else joint_bound <= declared,
        "finite_law_tail_range":observation["finite_law_tail_range"],"overall_risk":q["risk"],
        "calibration_adjusted_p_value":None if p is None else nonlinear._wire(p),
        "transfer_reference_check":transfer,"shared_discrepancy_outer":None if nuisance is None else list(map(nonlinear._wire,nuisance)),
        "scope":"iid one-trial families in the registered regime and same error law for the fixed forecast and acquisition",
        "support":"registered fixed spatial footprints, frame and time datum, with a common time translation for each calibration trial",
        "reference_assumptions":"reference intervals contain physical states and ideal analog responses, and the ideal sensor follows the registered transfer at the true shared discrepancy",
        "reporting_assumptions":"registered instrument coarsening for v1, with a uniform conditional joint-mask TV allowance at common analog signals for v2",
        "prior_adoption_independently_verified":False,"measurement_bounds_independently_verified":False,
        "iid_and_transfer_empirically_established":False,"acquisition_signatures_authenticated":False,
        "reporting_kernel_calibrated_by_these_trials":False,"scientific_qualification_established":False,
    }
    if mask_report is not None:
        result.update(format="scicert-calibrated-nonlinear-observation-result/2", reporting_calibration=mask_report,
                      reporting_kernel_calibrated_by_these_trials=mask_report["trial_count"] > 0 and kernel < 1,
                      reporting_assumptions=mask_report["assumptions"])
    return result


def evaluate_source(value, store, request):
    require(type(request) is bytes, "SCIENTIFIC_INDEPENDENT_REQUEST_REQUIRED")
    q = decode(request,vec.LIMITS)
    require(type(q) is dict and all(q.get(k) == value[k+"_digest"] for k in PINS)
            and all(q.get(k) == value[k] for k in ("regime","risk")), "SCIENTIFIC_ERROR_CALIBRATION_TARGET")
    return evaluate(request,adopted_digest=raw_digest(request),attachments=store)


def verify_signed_calibration_sources(request, *, adopted_digest, attachments, origin_signatures, expected_signers, trust, now, max_age):
    """Authenticate every adopted calibration stream against a separately supplied host trust snapshot."""
    from scicert.evidence.attestations import verify_attestation
    from scicert.policy.trust_snapshot import TrustSnapshot

    require(type(trust) is TrustSnapshot and trust.fresh(now,max_age), "STALE_TRUST_SNAPSHOT")
    result = evaluate(request,adopted_digest=adopted_digest,attachments=attachments)
    plan = decode(request,vec.LIMITS)
    streams = decode(attachments[plan["trial_register"]],vec.LIMITS)["streams"]
    if "reporting_calibration" in result:
        streams.update(result["reporting_calibration"]["origin_streams"])
    vec._fields(origin_signatures, streams, "ERROR_CALIBRATION_SIGNATURE_INVENTORY")
    vec._fields(expected_signers, streams, "ERROR_CALIBRATION_SIGNER_INVENTORY")
    dependencies = {adopted_digest,*result["originals"]}
    issuers = trust.issuers
    for role,key in streams.items():
        name = expected_signers[role]
        vec._label(name)
        envelope = origin_signatures[role]
        vec._fields(envelope, ("subject","purpose","signer_id","issued_at","payload","signature"), "ERROR_CALIBRATION_SIGNATURE")
        require(name in issuers and envelope["signer_id"] == name and type(envelope["payload"]) is dict
                and envelope["payload"].get("sha256") == key, "ERROR_CALIBRATION_ORIGIN")
        for field in ("payload","signature"):
            part = envelope[field]
            vec._fields(part, ("sha256","bytes","media_type"), "ERROR_CALIBRATION_SIGNATURE")
            vec._digest(part["sha256"])
        verify_attestation(envelope,attachments,issuers,subject=key,purpose="origin",evaluation_time=now,
                           max_age=max_age,withdrawn=trust.withdrawn)
        pub = issuers[name]["public_key"]
        dependencies.update((name,pub,raw_digest(bytes.fromhex(pub)),raw_digest(canonical(envelope)),envelope["signature"]["sha256"]))
    require(dependencies.isdisjoint(trust.withdrawn), "ERROR_CALIBRATION_ORIGIN_WITHDRAWN")
    return {**result, "acquisition_signatures_authenticated":True, "acquisition_signers":dict(expected_signers),
            "origin_trust_snapshot":trust.identity(),"origin_authority_dependencies":sorted(dependencies)}
