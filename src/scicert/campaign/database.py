import sqlite3
from contextlib import contextmanager
from pathlib import Path
from ..core.errors import require
from ..core.codec import canonical,decode,digest

class Database:
    def __init__(self,path,*,read_only=False):
        require(type(read_only) is bool, "DATABASE_ACCESS_MODE")
        self.path=str(path)
        self._read_only=read_only

    def _read_connection(self):
        uri = Path(self.path).resolve().as_uri() + "?mode=ro"
        return sqlite3.connect(uri, uri=True, timeout=30, isolation_level=None)

    def connect(self):
        if self._read_only:
            return self._read_connection()
        con=sqlite3.connect(self.path,timeout=30,isolation_level=None);con.execute('PRAGMA foreign_keys=ON');con.execute('PRAGMA synchronous=FULL');return con
    @contextmanager
    def transaction(self):
        require(not self._read_only, "DATABASE_READ_ONLY")
        con=self.connect()
        try:
            con.execute('BEGIN IMMEDIATE');yield con;con.commit()
        except BaseException:con.rollback();raise
        finally:con.close()

    @contextmanager
    def read_transaction(self):
        con = self._read_connection()
        try:
            con.execute("BEGIN")
            yield con
        finally:
            con.close()

def append_event(con,kind,payload):
    con.execute('CREATE TABLE IF NOT EXISTS audit (seq INTEGER PRIMARY KEY, previous TEXT, kind TEXT NOT NULL, payload BLOB NOT NULL, digest TEXT NOT NULL UNIQUE)')
    old=con.execute('SELECT seq,digest FROM audit ORDER BY seq DESC LIMIT 1').fetchone();seq=old[0]+1 if old else 0;previous=old[1] if old else None
    data={'seq':seq,'previous':previous,'kind':kind,'payload':payload};key=digest(data)
    con.execute('INSERT INTO audit VALUES (?,?,?,?,?)',(seq,previous,kind,canonical(payload),key));return key

def audit_chain(con):
    rows=con.execute('SELECT seq,previous,kind,payload,digest FROM audit ORDER BY seq')
    previous, events = None, 0
    for expected,(seq,prev,kind,raw,key) in enumerate(rows):
        require(seq==expected and prev==previous,'AUDIT_CHAIN_CORRUPTION')
        require(digest({'seq':seq,'previous':prev,'kind':kind,'payload':decode(raw)})==key,'AUDIT_CHAIN_CORRUPTION');previous=key
        events += 1
    return {'events':events,'head':previous}
