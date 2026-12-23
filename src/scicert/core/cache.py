"""Local cache identities bind semantics, limits and trust; never trust imported receipts."""
import hashlib
import hmac
import os
from pathlib import Path
from secrets import token_bytes
from tempfile import NamedTemporaryFile

from .codec import canonical,digest
from .errors import require

def cache_key(*,bundle,root,environment,runtime_environment,profile,checker,limits,snapshot=None):
    """Bind logical environment and actual host inventory separately.

    Strict callers supply the approved manifest digest; an explicit non-kernel
    backend can use None. Local receipt authentication is not a proof checker.
    """
    return digest({'bundle':bundle,'root':root,'environment':environment,'runtime_environment':runtime_environment,'profile':profile,'checker':checker,'limits':limits,'snapshot':snapshot})

class ReceiptCache:
    def __init__(self,directory):
        self.root=Path(directory)
        self.root.mkdir(parents=True,exist_ok=True)
        key=self.root/'.authentication-key'
        if not key.exists():
            pending=None
            try:
                with NamedTemporaryFile(dir=self.root,prefix='.pending-authentication-',delete=False) as stream:
                    pending=Path(stream.name)
                    stream.write(token_bytes(32))
                    stream.flush()
                    os.fsync(stream.fileno())
                try:
                    os.link(pending,key)
                except FileExistsError:
                    pass
                descriptor=os.open(self.root,os.O_RDONLY)
                try:
                    os.fsync(descriptor)
                finally:
                    os.close(descriptor)
            finally:
                if pending is not None:
                    pending.unlink(missing_ok=True)
        with key.open('rb') as stream:
            self.key=stream.read(33)
        require(len(self.key)==32,'CACHE_KEY_CORRUPTION')
    def put(self,key,receipt):
        from .store import ContentStore
        require(type(receipt) is dict and receipt.get('status')=='ACCEPTED','PREMISE_NOT_ACCEPTED')
        body={'cache_key':key,'receipt':receipt};mac=hmac.new(self.key,canonical(body),hashlib.sha256).hexdigest();return ContentStore(self.root/'entries').put_object({'body':body,'mac':mac})
    def get(self,object_id,key):
        from .store import ContentStore
        stored=ContentStore(self.root/'entries').get_object(object_id)
        require(type(stored) is dict and set(stored)=={'body','mac'}
                and type(stored['mac']) is str and stored['mac'].isascii(),'CACHE_AUTHENTICATION')
        body=stored['body']
        require(type(body) is dict and set(body)=={'cache_key','receipt'},'CACHE_AUTHENTICATION')
        expected=hmac.new(self.key,canonical(body),hashlib.sha256).hexdigest()
        require(hmac.compare_digest(expected,stored['mac']) and body['cache_key']==key,'CACHE_AUTHENTICATION')
        receipt=body['receipt']
        require(type(receipt) is dict and receipt.get('status')=='ACCEPTED','PREMISE_NOT_ACCEPTED')
        return receipt
