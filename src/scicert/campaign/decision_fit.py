"""One exact empirical-utility tree update from independently scored scientific decisions."""
from fractions import Fraction
from itertools import groupby

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..numerics.rational import format_q, rational
from . import decision_dataset, decision_harness, decision_study, identification_promotion as scoring
from .measured_fit import bounded, canonical_doc, _material

PROFILE = "exact-finite-decision-tree-step/v1"
CONFIG = "scicert-finite-decision-tree-fit/1"
TRAINER = "scicert-finite-decision-tree-trainer/1"


def _totals(rows, size):
    gain, correct = [Fraction()] * size, [0] * size
    for _, payoffs, flags in rows:
        for i in range(size):
            gain[i] = bounded(gain[i] + payoffs[i])
            correct[i] += flags[i]
    return gain, correct


def _leaf(choices, utility, correct, count):
    best = max(range(len(choices)), key=utility.__getitem__)
    return utility[best], {"choice": choices[best], "confidence": format_q(Fraction(correct[best], count))}


def _route(root, features):
    node, path = root, ()
    while "choice" not in node:
        branch = "at_most" if features[node["feature"]] <= rational(node["threshold"], 256) else "above"
        path += (branch,)
        node = node[branch]
    return path, node


def fit(pre, schema, rows, config):
    """Choose the single best relabel or split across occupied leaves. Unvisited leaves are preserved."""
    root = scoring._tree(pre, schema)
    choices = schema["choices"]
    count, size = len(rows), len(choices)
    minimum = config["minimum_leaf_cases"]
    threshold = rational(config["minimum_mean_gain"], 128)
    require(type(minimum) is int and minimum >= 1 and 0 <= threshold <= 1, "DECISION_FIT_CRITERION")
    leaves = {}
    for row in rows:
        path, node = _route(root, row[0])
        if path not in leaves:
            leaves[path] = node, []
        leaves[path][1].append(row)
    before = best_gain = Fraction()
    selected = None
    for path in sorted(leaves):
        node, group = leaves[path]
        n = len(group)
        utility, correct = _totals(group, size)
        baseline = utility[choices.index(node["choice"])]
        before = bounded(before + baseline)
        if n < minimum:
            continue
        best, replacement = _leaf(choices, utility, correct, n)
        # Order ties by simpler replacement, path, feature order, then increasing threshold.
        key = (0, path)
        gain = bounded(best - baseline)
        if gain > 0 and (gain > best_gain or (gain == best_gain and key < selected[0])):
            best_gain, selected = gain, (key, path, replacement)
        if n < 2 * minimum:
            continue
        for j, feature in enumerate(schema["features"]):
            points = sorted(group, key=lambda row: row[0][feature])
            left, hits = [Fraction()] * size, [0] * size
            nleft = 0
            for value, peers in groupby(points, key=lambda row: row[0][feature]):
                for _, scores, yes in peers:
                    nleft += 1
                    for k in range(size):
                        left[k] = bounded(left[k] + scores[k])
                        hits[k] += yes[k]
                if min(nleft, n - nleft) < minimum:
                    continue
                u, low = _leaf(choices, left, hits, nleft)
                high_scores = [bounded(a-b) for a, b in zip(utility, left, strict=True)]
                v, high = _leaf(choices, high_scores, [a-b for a, b in zip(correct, hits, strict=True)], n - nleft)
                gain = bounded(u + v - baseline)
                key = (1, path, j, value)
                if gain > 0 and (gain > best_gain or (gain == best_gain and key < selected[0])):
                    best_gain = gain
                    selected = key, path, {"feature": feature, "threshold": format_q(value), "at_most": low, "above": high}
    updated = decode(pre)
    applied = selected is not None and best_gain / count >= threshold
    if applied:
        _, path, replacement = selected
        parent, index = updated, "root"
        for index_in_path in path:
            parent, index = parent[index], index_in_path
        parent[index] = replacement
    expected = canonical(updated) if applied else pre
    scoring._tree(expected, schema)
    return expected, {"mean_utility_before": format_q(before / count),
                      "mean_utility_after": format_q((before + (best_gain if applied else 0)) / count),
                      "update_applied": applied, "best_mean_gain": format_q(best_gain / count)}


def replay(store, ledger, draft, pre, trust, now, max_age, *, provided=None, post=None, terminal=None, emit=False, register_sources=False):
    require(ledger is not None, "DECISION_FIT_LINEAGE_REQUIRED")
    con = store.connection
    require(type(pre) is bytes and raw_digest(pre) == draft["pre"] and con.in_transaction, "TRAINER_CHECKPOINT_BYTES")
    executable = canonical_doc(_material(con, draft["trainer_artifact"], provided), ("config",), TRAINER)
    require(executable["config"] == draft["config"], "DECISION_FIT_CONFIG")
    config = canonical_doc(_material(con, draft["config"], provided), ("minimum_leaf_cases", "minimum_mean_gain"), CONFIG)
    rows, records = [], set()
    schema = None
    for dataset in draft["datasets"]:
        declaration, part = decision_dataset.reopen(store, ledger, dataset, draft["trainer"], trust, now, max_age)
        coordinates = {k: declaration[k] for k in ("features", "choices")}
        require((schema is None or schema == coordinates) and records.isdisjoint(declaration["records"])
                and len(rows) + len(part) <= 128, "DECISION_FIT_DATASET")
        schema = coordinates
        records.update(declaration["records"])
        rows.extend(part)
    harnesses = decision_study.harness_spec(con, draft)
    if harnesses is not None:
        pins = [harnesses[k] for k in ("reference", "alternate")]
        decision_harness.load(harnesses, schema["features"], {pin: _material(con, pin, provided) for pin in pins})
    attempt_sources = job_sources(store, ledger, draft, pre, trust, now, max_age, provided=provided,
                                  registering=register_sources)
    expected, details = fit(pre, schema, rows, config)
    checked = terminal is not None and terminal["status"] == "completed"
    if checked:
        require(details["update_applied"] and post == expected and raw_digest(expected) == terminal["post"],
                "DECISION_FIT_POST_MISMATCH")
        require(terminal["totals"]["optimizer_steps"] == 1 and terminal["totals"]["examples_seen"] == len(rows),
                "DECISION_FIT_COUNTERS")
    else:
        require(post is None, "DECISION_FIT_POST_MISMATCH")
    return {"profile": PROFILE, "pre": draft["pre"], "expected_post": raw_digest(expected), "rows": len(rows),
            "datasets": draft["datasets"], "fit_source_dependencies": sorted(attempt_sources), **details, **({"checkpoint": decode(expected)} if emit else {}),
            "parameter_transition_verified": checked, "external_execution_independently_observed": False,
            "generalization_established": False, "promotion_authorized": False}



def job_sources(store, ledger, draft, pre, trust, now, max_age, *, provided=None, registering=False):
    """Include the actual fit files and strict JSON aliases in managed exposure and ancestry."""
    con = store.connection
    manifest = store.current_training_use("dataset", draft["datasets"][0])["manifest"]
    require(manifest.get("format") == decision_dataset.FORMAT, "DECISION_FIT_DATASET")
    material = {draft[k] for k in ("config", "trainer_artifact", "environment", "reference_harness", "alternate_harness")}
    identities = {draft["pre"], manifest["records"][0], *material}
    for blob in [pre, *(_material(con, pin, provided) for pin in material)]:
        try:
            normalized = canonical(decode(blob))
        except VerificationError:
            continue  # Opaque binaries have only a byte identity.
        identities.add(raw_digest(normalized))
    closure, authorities = ledger.register_fit_inputs(manifest["exposures"][0], identities, trust, now=now, max_age=max_age,
        return_authority=True, reserved_connection=con, record_in_transaction=registering)
    return set(closure) | set(authorities)

def checkpoint_dependencies(store, draft, receipt, envelope, raw, trust, *, bind):
    from .lineage import _attestation_identities
    from .routed_selection import parents
    con = store.connection
    identities = {draft[k] for k in ("config", "trainer_artifact", "environment", "reference_harness", "alternate_harness")}
    identities.update(_attestation_identities(envelope), parents(con, draft, receipt["attempt"]))
    if "decision_study" in draft:
        study = draft["decision_study"]
        identities.update(decision_study.training_authorities(con, study))
        frame = decision_study.source_binding(con, study).get("source_frame")
        if frame is not None:
            # Local quarantine uses typed ancestry. Source withdrawal must reach every
            # descendant, even if the external trust snapshot has not changed.
            sources = {frame["sha256"], *frame["modules"]}
            if bind:
                con.executemany("INSERT OR IGNORE INTO training_dependencies VALUES ('checkpoint',?,'source',?)",
                                ((receipt["post"], item) for item in sorted(sources)))
            recorded = {item for item, in con.execute("SELECT parent FROM training_dependencies WHERE kind='checkpoint' "
                                                       "AND identity=? AND parent_kind='source'", (receipt["post"],))}
            require(sources <= recorded, "DECISION_FIT_ANCESTRY")
    saved_inputs = con.execute("SELECT identities FROM decision_fit_inputs WHERE attempt=?", (receipt["attempt"],)).fetchone()
    require(saved_inputs is not None, "DECISION_FIT_ANCESTRY")
    identities.update(decode(saved_inputs[0]))
    identities.update((raw_digest(raw), receipt["attempt"], receipt["trace"],
                       raw_digest(bytes.fromhex(trust.issuers[draft["trainer"]]["public_key"]))))
    if bind:
        con.executemany("INSERT OR IGNORE INTO training_dependencies VALUES ('checkpoint',?,'decision_update',?)",
                        ((receipt["post"], item) for item in sorted(identities)))
    actual = {r[0] for r in con.execute("SELECT parent FROM training_dependencies WHERE kind='checkpoint' "
                                        "AND identity=? AND parent_kind='decision_update'", (receipt["post"],))}
    require(identities <= actual, "DECISION_FIT_ANCESTRY")
    return store.current_training_use("checkpoint", receipt["post"], withdrawn=trust.withdrawn | trust.advisories)["usable"]


def promotion_binding(gate, p, trust, now, max_age, *, cutoff):
    """Reopen the signed completed fit for a campaign that has reserved scientific decision training."""
    from .trainer_updates import _attest, _draft, _terminal
    con = gate.store.connection
    study = decision_study.registered(con, p["campaign"], p["baseline"])
    require((study is not None) == ("decision_transfer" in p), "DECISION_STUDY_PROMOTION_BINDING")
    source = decision_study.source_binding(con, study)
    require(("decision_frame_source" in p) == ("source_frame" in source)
            and p.get("decision_frame_source") == source.get("source_frame"), "SOURCE_DECISION_PROTOCOL_BINDING")
    if not con.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='trainer_attempts'").fetchone():
        require(study is None, "DECISION_FIT_COMPLETED_UPDATE_REQUIRED")
        return None
    rows = con.execute("""SELECT id,request,opened,receipt,trace,envelope,payload,signature FROM trainer_attempts
        WHERE campaign=? AND json_extract(CAST(request AS TEXT),'$.pre')=?
        AND json_extract(CAST(request AS TEXT),'$.fit_replay')=? ORDER BY rowid""", (p["campaign"], p["baseline"], PROFILE))
    reserved = False
    for attempt, request, opened, raw, trace, envelope, payload, signature in rows:
        reserved = True
        if raw is None:
            continue
        terminal = _terminal(raw, trace, attempt)
        if terminal["post"] != p["candidate"]:
            continue
        draft = _draft(request)
        require(raw_digest(request) == attempt and draft["pre"] == terminal["pre"] and draft["campaign"] == p["campaign"]
                and draft["reference_harness"] == p["harness_digest"] and draft["trainer"] == p["producer"]
                and p.get("decision_scoring", {}).get("rule") == scoring.TREE, "DECISION_FIT_PROMOTION_BINDING")
        if study is not None:
            decision_study.check_order(con, study, attempt, opened)
            require(decision_study.bind_promotion(gate, p, draft, opened, trust, now, max_age) == study,
                    "DECISION_STUDY_PROMOTION_BINDING")
        else:
            require("decision_study" not in draft, "DECISION_STUDY_PROMOTION_BINDING")
        env = decode(envelope)
        require(opened < env["issued_at"] <= cutoff, "DECISION_FIT_PROMOTION_ORDER")
        _attest(raw, env, {env["payload"]["sha256"]: payload, env["signature"]["sha256"]: signature}, draft["trainer"], trust, now)
        require(checkpoint_dependencies(gate.store, draft, terminal, env, raw, trust, bind=False), "TRAINER_INPUT_WITHDRAWN")
        pre = _material(con, draft["pre"], None)
        post = _material(con, terminal["post"], None)
        manifest = gate.store.current_training_use("checkpoint", p["candidate"])["manifest"]
        require(manifest["parents"] == [draft["pre"]] and manifest["datasets"] == draft["datasets"], "TRAINER_POST_ANCESTRY")
        result = replay(gate.store, gate.lineage, draft, pre, trust, now, max_age, post=post, terminal=terminal)
        recorded = con.execute("SELECT identities FROM decision_fit_inputs WHERE attempt=?", (attempt,)).fetchone()
        require(recorded == (canonical(result["fit_source_dependencies"]),), "DECISION_FIT_ANCESTRY")
        scoring._tree(post, p["decision_scoring"])
        return {"trainer_attempt": attempt, "trainer_receipt": raw_digest(raw), "datasets": draft["datasets"],
                "profile": PROFILE, "parameter_transition_verified": result["parameter_transition_verified"],
                **({"prospective_study": study, **source} if study else {})}
    require(not reserved and study is None, "DECISION_FIT_COMPLETED_UPDATE_REQUIRED")
    return None
