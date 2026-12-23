"""Content commitments for evaluation observations kept outside the trainer's material store."""
import re

from ..core.budget import Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require


MODE = "sealed-observations/v1"
_JSON_START = re.compile(rb'[ \t\r\n]*(?:[{"\[0-9-]|true|false|null)')


def json_identity(raw):
    """Return the identity of the strict SciCert JSON value, or None for other formats."""
    if not _JSON_START.match(raw):
        return None
    try:
        document = decode(raw)
    except VerificationError as error:
        if error.status == "RESOURCE_LIMIT":
            raise
        return None
    return raw_digest(canonical(document))


def require_selected_original(raw, *, source, normalized):
    """Bind an opaque custody release to its bytes and any strict JSON alias."""
    require(type(raw) is bytes and raw_digest(raw) == source, "CUSTODY_SUBSTITUTED")
    require((json_identity(raw) or source) == normalized, "CUSTODY_NORMALIZATION")
    return raw


def evaluation_custody(originals):
    """Build the study declaration from original baseline and future evaluation observations."""
    require(type(originals) is dict and originals, "SCIENTIFIC_PROTOCOL_EVALUATION_CUSTODY")
    result = {}
    for source, raw in originals.items():
        require(type(raw) is bytes and raw and raw_digest(raw) == source, "SCIENTIFIC_PROTOCOL_MATERIAL")
        result[source] = json_identity(raw)
    return {"mode": MODE, "observations": result}


def enabled(con):
    return con.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='science_public_content'").fetchone() is not None


def initialize(con):
    if enabled(con):
        return
    con.execute("CREATE TABLE science_public_content(source TEXT PRIMARY KEY, content TEXT NOT NULL)")
    con.execute("CREATE INDEX science_public_content_identity ON science_public_content(content)")
    con.execute("CREATE TABLE science_sealed_observations(protocol TEXT NOT NULL REFERENCES science_protocols(id), "
                "source TEXT NOT NULL, json_digest TEXT, PRIMARY KEY(protocol,source))")
    con.execute("CREATE INDEX science_sealed_source ON science_sealed_observations(source)")
    con.execute("CREATE INDEX science_sealed_json ON science_sealed_observations(json_digest)")


def check_public(con, originals):
    reserve_private_simulation_material(con, set(originals) | {v for v in originals.values() if v})
    # Older databases and earlier writers can have public materials without a content index.
    for source, raw in con.execute("SELECT digest,original FROM science_protocol_materials m "
                                   "WHERE NOT EXISTS (SELECT 1 FROM science_public_content i WHERE i.source=m.digest)"):
        require(raw_digest(raw) == source, "SCIENTIFIC_PROTOCOL_HISTORY")
        con.execute("INSERT INTO science_public_content VALUES (?,?)", (source, json_identity(raw) or source))
    for source, normalized in originals.items():
        exposed = con.execute("SELECT 1 FROM science_public_content WHERE source=? OR content=? LIMIT 1",
                              (source, normalized or source)).fetchone()
        require(exposed is None, "SCIENTIFIC_PROTOCOL_OBSERVATION_ALREADY_PUBLIC")


def index_public(con, source, raw):
    """Any later protocol that publishes materials must respect the adopted reservations."""
    check_decision_public(con, source, raw)
    if not enabled(con):
        return
    known = con.execute("SELECT content FROM science_public_content WHERE source=?", (source,)).fetchone()
    normalized = known[0] if known else json_identity(raw) or source
    protected = con.execute("SELECT 1 FROM science_sealed_observations s JOIN science_protocols p ON p.id=s.protocol "
                            "WHERE p.adopted_at IS NOT NULL AND (s.source=? OR s.json_digest=?) LIMIT 1",
                            (source, normalized)).fetchone()
    require(protected is None, "SCIENTIFIC_PROTOCOL_SEALED_MATERIAL")
    con.execute("INSERT OR IGNORE INTO science_public_content VALUES (?,?)", (source, normalized))


# These stores append immutable originals. A per-store row cursor also catches rows
# added by an older installed writer without decoding the entire archive again.
_PUBLIC_STORES = (("science_protocol_materials", "digest", "original"),
                  ("trainer_update_files", "id", "contents"),
                  ("decision_dataset_originals", "id", "original"))


def _exists(con, table):
    return con.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name=?", (table,)).fetchone() is not None


def reserve_private_simulation_material(con, pins):
    """A later holdout may not reclassify an already used public original, alias or authority."""
    _index_completed_simulations(con)
    if _exists(con, "decision_simulation_public"):
        known = con.execute("SELECT 1 FROM decision_simulation_public WHERE id IN "
                            "(SELECT value FROM json_each(?)) LIMIT 1", (canonical(sorted(set(pins))).decode("ascii"),)).fetchone()
        require(known is None, "DECISION_SIMULATION_ALREADY_PUBLIC")


def _index_completed_simulations(con):
    # Older gates archived the original files in completed reports but did not
    # index their public model identities. Inspect each immutable result once.
    if not _exists(con, "promotion_results"):
        return
    last = con.execute("SELECT MAX(rowid) FROM promotion_results").fetchone()[0]
    if last is None:
        return
    con.execute("CREATE TABLE IF NOT EXISTS decision_simulation_cursor(slot INTEGER PRIMARY KEY, last_row INTEGER NOT NULL)")
    row = con.execute("SELECT last_row FROM decision_simulation_cursor WHERE slot=1").fetchone()
    after = row[0] if row else 0
    if last <= after:
        return
    from . import identification_promotion, promotion_panel
    records = con.execute("""
        SELECT f.id,f.protocol,f.receipt,r.report,r.receipt,r.evaluator,r.review FROM promotion_results r
        JOIN promotion_freezes f ON f.id=r.id WHERE r.rowid>? AND r.rowid<=?
        AND instr(CAST(r.receipt AS TEXT), '"simulation_digests":')>0
        """, (after, last))
    for key, full, frozen, signed, receipt, evaluator, review in records:
        report = decode(signed)
        subject = raw_digest(canonical(report))
        protocol = decode(full)
        require(raw_digest(canonical(protocol)) == key == report["protocol"] and subject == decode(receipt)["report"] ==
                decode(evaluator)["envelope"]["subject"] == decode(review)["envelope"]["subject"],
                "DECISION_SIMULATION_PUBLIC_HISTORY")
        p = promotion_panel.project(protocol, key, decode(frozen).get("panel_draw"))
        pins = identification_promotion.reported_simulations(p, report)
        _remember_simulation_public(con, _public_ancestry(con, pins))
    con.execute("INSERT OR REPLACE INTO decision_simulation_cursor VALUES (1,?)", (last,))


def _remember_simulation_public(con, ids):
    con.execute("CREATE TABLE IF NOT EXISTS decision_simulation_public(id TEXT PRIMARY KEY)")
    con.executemany("INSERT OR IGNORE INTO decision_simulation_public VALUES (?)", ((k,) for k in ids))


def _public_ancestry(con, pins):
    return {r[0] for r in con.execute("""
        WITH RECURSIVE ids(id) AS (SELECT value FROM json_each(?)
            UNION SELECT j.value FROM ids JOIN lineage_sources s ON s.source=ids.id JOIN json_each(s.parents) j)
        SELECT id FROM ids
        """, (canonical(sorted(pins)).decode("ascii"),))}


def check_simulation_public(con, pins, *, remember=False):
    """Check the recorded ancestry of public physics against every local custody regime."""
    if not pins:
        return
    closure = _public_ancestry(con, pins)
    packet = (canonical(sorted(closure)).decode("ascii"),)
    def absent(query):
        hit = con.execute("WITH ids(id) AS (SELECT value FROM json_each(?)) " + query + " LIMIT 1", packet).fetchone()
        require(hit is None, "DECISION_SIMULATION_SEALED_MATERIAL")

    absent("SELECT 1 FROM ids JOIN lineage_holdout_members ON source=id UNION ALL "
           "SELECT 1 FROM ids JOIN lineage_holdouts ON family=id")
    if _exists(con, "science_future_members"):
        absent("SELECT 1 FROM ids JOIN science_future_members ON source=id UNION ALL "
               "SELECT 1 FROM ids JOIN science_future_families ON family=id")
    if _exists(con, "science_sealed_observations"):
        absent("SELECT 1 FROM ids JOIN science_sealed_observations s ON s.source=ids.id OR s.json_digest=ids.id "
               "JOIN science_protocols p ON p.id=s.protocol WHERE p.adopted_at IS NOT NULL")
    if remember:
        _remember_simulation_public(con, closure)


def _decision_content(raw, source):
    if not _JSON_START.match(raw):
        return source
    # Ignorable JSON whitespace can make a second encoding exceed the ordinary wire limit.
    # Every committed JSON value itself must fit SciCert's ordinary value and canonical limits.
    try:
        value = decode(raw, Limits(bytes=max(len(raw), Limits().bytes)))
        return raw_digest(canonical(value))
    except VerificationError:
        return source


def _index_decision_content(con, source, raw):
    # The caller already verified the original against source before entering the store.
    known = con.execute("SELECT content FROM decision_public_content WHERE source=?", (source,)).fetchone()
    if known is not None:
        return known[0]
    content = _decision_content(raw, source)
    con.execute("INSERT INTO decision_public_content VALUES (?,?)", (source, content))
    return content


def _content_index(con):
    con.execute("CREATE TABLE IF NOT EXISTS decision_public_content(source TEXT PRIMARY KEY, content TEXT NOT NULL)")
    con.execute("CREATE INDEX IF NOT EXISTS decision_public_json ON decision_public_content(content)")


def check_decision_materials(con, protected):
    """Reject reservations that intersect raw or equivalent JSON already published in any training store."""
    _content_index(con)
    con.execute("CREATE TABLE IF NOT EXISTS decision_public_cursors(store TEXT PRIMARY KEY, last_row INTEGER NOT NULL)")
    for table, key, blob in _PUBLIC_STORES:
        if not _exists(con, table):
            continue
        cursor = con.execute("SELECT last_row FROM decision_public_cursors WHERE store=?", (table,)).fetchone()
        after = cursor[0] if cursor else 0
        last = after
        for last, source, raw in con.execute(f"SELECT rowid,{key},{blob} FROM {table} WHERE rowid>? ORDER BY rowid", (after,)):
            require(raw_digest(raw) == source, "DECISION_STUDY_PUBLIC_HISTORY")
            _index_decision_content(con, source, raw)
        if last != after:
            con.execute("INSERT OR REPLACE INTO decision_public_cursors VALUES (?,?)", (table, last))
    pins = canonical(sorted(protected)).decode("ascii")
    if _exists(con, "trainer_attempts"):
        # Legacy trainers retained just the raw digest for some pre/post checkpoints.
        # Each expression index also follows receipts filled in after the job was opened.
        for field, path in (("request", "pre"), ("receipt", "post")):
            expr = f"json_extract(CAST({field} AS TEXT),'$.{path}')"
            con.execute(f"CREATE INDEX IF NOT EXISTS decision_checkpoint_{path} ON trainer_attempts({expr})")
            used = con.execute(f"SELECT 1 FROM trainer_attempts WHERE {expr} IN (SELECT value FROM json_each(?)) LIMIT 1",
                               (pins,)).fetchone()
            require(used is None, "DECISION_STUDY_ALREADY_PUBLIC")
    blocked = con.execute("""
        WITH pins(id) AS (SELECT value FROM json_each(?))
        SELECT 1 FROM pins JOIN decision_public_content ON source=id
        UNION ALL SELECT 1 FROM pins JOIN decision_public_content ON content=id LIMIT 1
        """, (pins,)).fetchone()
    require(blocked is None, "DECISION_STUDY_ALREADY_PUBLIC")


def check_decision_public(con, source, raw, *, checkpoint=False):
    """Guard publication of verified bytes; remember unretained checkpoint identities for future studies."""
    reserved = _exists(con, "decision_study_holdouts")
    if checkpoint:
        _content_index(con)
    elif not reserved:
        return
    # An upgraded database can have reserved holdouts but no public-content index yet.
    if _exists(con, "decision_public_content"):
        content = _index_decision_content(con, source, raw)
    else:
        content = _decision_content(raw, source)
    if not reserved:
        return
    blocked = con.execute("""
        SELECT 1 FROM lineage_holdout_members m JOIN decision_study_holdouts d USING(holdout)
          WHERE m.source IN (?,?)
        UNION ALL SELECT 1 FROM lineage_holdouts h JOIN decision_study_holdouts d USING(holdout)
          WHERE h.family IN (?,?) LIMIT 1
        """, (source, content, source, content)).fetchone()
    require(blocked is None, "DECISION_STUDY_SEALED_MATERIAL")


def receive(con, protocol, required, attachments):
    """Verify supplied originals in memory. A partially signed protocol can resume from its commitments."""
    initialize(con)
    for source in required:
        if source in attachments:
            raw = attachments[source]
            require(type(raw) is bytes and raw and raw_digest(raw) == source, "SCIENTIFIC_PROTOCOL_MATERIAL")
            normalized = json_identity(raw)
            con.execute("INSERT OR IGNORE INTO science_sealed_observations VALUES (?,?,?)",
                        (protocol, source, normalized))
            require(con.execute("SELECT json_digest FROM science_sealed_observations WHERE protocol=? AND source=?",
                                (protocol, source)).fetchone() == (normalized,), "SCIENTIFIC_PROTOCOL_HISTORY")
    return commitments(con, protocol)


def commitments(con, protocol):
    return dict(con.execute("SELECT source,json_digest FROM science_sealed_observations WHERE protocol=?", (protocol,)))
