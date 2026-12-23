"""Durable fixed-N campaigns. Local locking alone does not establish eligibility."""
from .database import Database,append_event,audit_chain
from ..core.codec import DOMAIN,canonical,decode,raw_digest
from ..core.errors import require

class Campaign(Database):
    @classmethod
    def create(cls,path,protocol,*,retry_limit=None):
        require(type(protocol) is dict,'PROTOCOL_TYPE')
        raw=canonical(protocol);protocol=decode(raw)
        n=protocol.get('sample_count');require(type(n) is int and n>0,'SAMPLE_COUNT')
        if retry_limit is None:retry_limit=protocol.get('retry_limit',0)
        require(type(retry_limit) is int and 0<=retry_limit<2**63,'RETRY_LIMIT');db=cls(path)
        if 'retry_limit' in protocol:require(retry_limit==protocol['retry_limit'],'PROTOCOL_MISMATCH')
        protocol_digest=raw_digest(DOMAIN+raw)
        with db.transaction() as con:
            con.execute('CREATE TABLE IF NOT EXISTS metadata (singleton INTEGER PRIMARY KEY CHECK(singleton=1), protocol BLOB NOT NULL, protocol_digest TEXT NOT NULL, n INTEGER NOT NULL, retry_limit INTEGER NOT NULL, state TEXT NOT NULL, commitment BLOB, allocation BLOB)')
            old=con.execute('SELECT protocol,retry_limit FROM metadata').fetchone()
            if old is None:
                con.execute('INSERT INTO metadata VALUES (1,?,?,?,?,?,?,?)',(raw,protocol_digest,n,retry_limit,'DRAFT',None,None));append_event(con,'campaign-created',{'protocol':protocol_digest,'n':n,'retry_limit':retry_limit})
            else:require(old==(raw,retry_limit),'CAMPAIGN_METADATA_CONFLICT')
            con.execute('CREATE TABLE IF NOT EXISTS draws (id INTEGER PRIMARY KEY, input BLOB NOT NULL, input_digest TEXT NOT NULL, final TEXT, selected INTEGER, enclosure BLOB)')
            con.execute('CREATE TABLE IF NOT EXISTS attempts (draw INTEGER NOT NULL REFERENCES draws(id), number INTEGER NOT NULL, status TEXT NOT NULL, evidence BLOB NOT NULL, request_id TEXT NOT NULL UNIQUE, PRIMARY KEY(draw,number))')
        return db
    def lock(self,commitment=None,allocation=None):
        # Cryptographic validation and external origin are assessed separately.
        com=canonical(commitment) if commitment is not None else None;alloc=canonical(allocation) if allocation is not None else None
        with self.transaction() as con:
            old=con.execute('SELECT state,commitment,allocation FROM metadata').fetchone();require(old is not None,'CAMPAIGN_MISSING')
            if old[0]!='DRAFT':
                was_locked=old[0] in ('LOCKED','RUNNING','SEALED')
                if old[0]=='ABORTED':
                    was_locked=con.execute("SELECT 1 FROM audit WHERE kind='campaign-locked' LIMIT 1").fetchone() is not None
                require(was_locked and old[1:]==(com,alloc),'PROTOCOL_MUTATION')
                return 'EXISTING'
            con.execute("UPDATE metadata SET state='LOCKED',commitment=?,allocation=?",(com,alloc));append_event(con,'campaign-locked',{'commitment':commitment,'allocation':allocation});return 'LOCKED'
    def draw(self,index,input_value):
        require(type(index) is int and index>=0,'DRAW_INDEX')
        raw=canonical(input_value);key=raw_digest(DOMAIN+raw)
        with self.transaction() as con:
            old=con.execute('SELECT input,input_digest FROM draws WHERE id=?',(index,)).fetchone()
            if old is not None:require(old==(raw,key),'RETRY_CHANGED_INPUT');return 'EXISTING'
            state,n=con.execute('SELECT state,n FROM metadata').fetchone();require(state in ['LOCKED','RUNNING'],'CAMPAIGN_NOT_RUNNING')
            count=con.execute('SELECT count(*) FROM draws').fetchone()[0];require(type(index) is int and index==count and index<n,'DRAW_ORDER_OR_REPLACEMENT')
            con.execute('INSERT INTO draws (id,input,input_digest) VALUES (?,?,?)',(index,raw,key));con.execute("UPDATE metadata SET state='RUNNING'");append_event(con,'draw-recorded',{'index':index,'input_digest':key});return key
    def record_failure(self,index,input_digest,diagnostic,*,request_id):
        require(type(index) is int and index>=0,'DRAW_INDEX')
        require(type(diagnostic) is str and bool(diagnostic),'FAILURE_DIAGNOSTIC');return self._attempt(index,input_digest,'FAILED',{'diagnostic':diagnostic},request_id)
    def verify_attempt(self,index,input_digest,bundle,candidate,certificate,*,request_id,backend='strict-lean',proof_backend=None):
        require(type(index) is int and index>=0,'DRAW_INDEX')
        from ..core.verifier import Verifier
        verifier=Verifier(bundle,backend=backend,proof_backend=proof_backend);result=verifier.check_root(certificate);require(result['status']=='ACCEPTED','PREMISE_NOT_ACCEPTED')
        checked=verifier.result(certificate);meta=checked.metadata;require(meta.get('kind')=='qoi-error' and meta['candidate']==candidate,'PREMISE_TYPE')
        with self.read_transaction() as con:
            row=con.execute('SELECT input FROM draws WHERE id=?',(index,)).fetchone();require(row is not None,'DRAW_MISSING');inp=decode(row[0])
            protocol=decode(con.execute('SELECT protocol FROM metadata').fetchone()[0]);require(protocol.get('model')==meta['model'],'PREMISE_MODEL_MISMATCH')
        from ..numerics.rational import rational
        x=rational(inp['input']);model=verifier.payload(meta['model']);require(verifier.vector(meta['rhs'])==[x*b for b in verifier.vector(model['rhs_coefficient'])],'DRAW_RHS_MISMATCH')
        return self._attempt(index,input_digest,'VERIFIED',{'candidate':candidate,'certificate':certificate,'bundle':verifier.bundle,'receipt':result},request_id)
    def _attempt(self,index,input_digest,status,evidence,request_id):
        require(type(request_id) is str and bool(request_id),'IDEMPOTENCY_KEY_REQUIRED')
        raw=canonical(evidence)
        with self.transaction() as con:
            old=con.execute('SELECT a.draw,a.number,a.status,a.evidence,d.input_digest FROM attempts a JOIN draws d ON a.draw=d.id WHERE a.request_id=?',(request_id,)).fetchone()
            if old is not None:
                require((old[0],old[2],old[3],old[4])==(index,status,raw,input_digest),'IDEMPOTENCY_CONFLICT');return old[1]
            state,limit=con.execute('SELECT state,retry_limit FROM metadata').fetchone();require(state=='RUNNING','CAMPAIGN_NOT_RUNNING')
            row=con.execute('SELECT input_digest,final FROM draws WHERE id=?',(index,)).fetchone();require(row is not None,'DRAW_MISSING');require(row[0]==input_digest,'RETRY_CHANGED_INPUT');require(row[1] is None,'DRAW_FINALIZED')
            number=con.execute('SELECT count(*) FROM attempts WHERE draw=?',(index,)).fetchone()[0];require(number<=limit,'RETRY_LIMIT')
            con.execute('INSERT INTO attempts VALUES (?,?,?,?,?)',(index,number,status,raw,request_id));append_event(con,'attempt-recorded',{'draw':index,'attempt':number,'request_id':request_id,'status':status,'evidence':raw_digest(DOMAIN+raw)});return number
    def finalize(self,index,*,fallback=None):
        require(type(index) is int and index>=0,'DRAW_INDEX')
        with self.transaction() as con:
            state=con.execute('SELECT state FROM metadata').fetchone()[0];draw=con.execute('SELECT final,enclosure FROM draws WHERE id=?',(index,)).fetchone();require(draw is not None,'DRAW_MISSING')
            if draw[0] is not None:
                require((draw[0]=='FALLBACK' and fallback is not None and draw[1]==canonical(fallback)) or (draw[0]=='VERIFIED' and fallback is None),'IDEMPOTENCY_CONFLICT');return 'EXISTING'
            require(state=='RUNNING','CAMPAIGN_NOT_RUNNING')
            if fallback is not None:
                # A fallback is a producer record until verified against model support.
                from ..numerics.rational import interval
                interval(fallback);status='FALLBACK';selected=None;enclosure=fallback
            else:
                row=con.execute("SELECT number,evidence FROM attempts WHERE draw=? AND status='VERIFIED' ORDER BY number LIMIT 1",(index,)).fetchone();require(row is not None,'NO_VERIFIED_ATTEMPT');selected=row[0];status='VERIFIED';enclosure=None
            con.execute('UPDATE draws SET final=?,selected=?,enclosure=? WHERE id=?',(status,selected,canonical(enclosure),index));append_event(con,'draw-finalized',{'draw':index,'status':status,'selected':selected});return status
    def seal(self):
        with self.transaction() as con:
            state,n=con.execute('SELECT state,n FROM metadata').fetchone()
            if state=='SEALED':return 'EXISTING'
            count,finished=con.execute('SELECT count(*),sum(final IS NOT NULL) FROM draws').fetchone();require(state=='RUNNING' and count==n and finished==n,'INCOMPLETE_RUN')
            con.execute("UPDATE metadata SET state='SEALED'");append_event(con,'campaign-sealed',{'n':n});return 'SEALED'
    def abort(self):
        with self.transaction() as con:
            state=con.execute('SELECT state FROM metadata').fetchone()[0];require(state!='SEALED','SEALED_RUN')
            if state=='ABORTED':return 'EXISTING'
            con.execute("UPDATE metadata SET state='ABORTED'");append_event(con,'campaign-aborted',{});return 'ABORTED'
    def snapshot(self):
        with self.read_transaction() as con:
            protocol,key,n,retry,state,commitment,allocation=con.execute('SELECT protocol,protocol_digest,n,retry_limit,state,commitment,allocation FROM metadata').fetchone()
            draws=[{'index':i,'input':decode(raw),'input_digest':h,'final':final,'selected_attempt':selected,'enclosure':decode(enc) if enc is not None else None} for i,raw,h,final,selected,enc in con.execute('SELECT id,input,input_digest,final,selected,enclosure FROM draws ORDER BY id')]
            return {'protocol':decode(protocol),'protocol_digest':key,'sample_count':n,'retry_limit':retry,'state':state,'commitment':decode(commitment) if commitment else None,'allocation':decode(allocation) if allocation else None,'draws':draws,'audit':audit_chain(con)}
