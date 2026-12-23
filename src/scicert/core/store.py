"""Append-only atomic content storage. The SQLite index is optional and rebuildable."""
from pathlib import Path
import os,re,tempfile
from .codec import canonical,digest,raw_digest,read_limited
from .errors import require

class ContentStore:
    def __init__(self,directory):self.root=Path(directory);self.root.mkdir(parents=True,exist_ok=True)
    def _path(self,key,kind):
        require(re.fullmatch(r'sha256:[0-9a-f]{64}',key) is not None,'DIGEST_TYPE')
        require(kind in ['object','attachment'],'STORE_KIND');p=self.root/kind/key[7:9]/key[9:];p.parent.mkdir(parents=True,exist_ok=True);return p
    def _publish(self,key,raw,kind):
        path=self._path(key,kind);temp=None
        try:
            with tempfile.NamedTemporaryFile(dir=path.parent,prefix='.pending-',delete=False) as stream:
                temp=Path(stream.name);stream.write(raw);stream.flush();os.fsync(stream.fileno())
            try:os.link(temp,path)
            except FileExistsError:
                with path.open('rb') as existing:require(existing.read(len(raw)+1)==raw,'STORE_IDENTITY_CONFLICT')
            descriptor=os.open(path.parent,os.O_RDONLY)
            try:os.fsync(descriptor)
            finally:os.close(descriptor)
        finally:
            if temp is not None:temp.unlink(missing_ok=True)
        return key
    def put_object(self,value):return self._publish(digest(value),canonical(value),'object')
    def put_attachment(self,raw):return self._publish(raw_digest(raw),raw,'attachment')
    def get_object(self, key):
        with self._path(key, 'object').open('rb') as stream:
            value = read_limited(stream)
        require(digest(value) == key, 'STORE_CORRUPTION')
        return value
    def get_attachment(self,key,*,max_bytes=None):
        path=self._path(key,'attachment')
        if max_bytes is None:
            raw=path.read_bytes()
        else:
            require(type(max_bytes) is int and max_bytes>=0,'STORE_SIZE_LIMIT')
            with path.open('rb') as stream:raw=stream.read(max_bytes+1)
            require(len(raw)<=max_bytes,'STORE_SIZE_LIMIT')
        require(raw_digest(raw)==key,'STORE_CORRUPTION');return raw
    def recover(self):
        # Pending files have never been published and can be removed after restart.
        removed=0
        for path in self.root.glob('*/*/.pending-*'):path.unlink();removed+=1
        return {'unpublished_files_removed':removed}


class StoredAttachments:
    """Read published attachments by digest, including bounded scientific observations."""

    def __init__(self, store: ContentStore):
        self.store = store

    def __contains__(self, key):
        return self.store._path(key, "attachment").is_file()

    def __getitem__(self, key):
        return self.store.get_attachment(key)

    def get_bounded(self, key, maximum_bytes):
        try:
            return self.store.get_attachment(key, max_bytes=maximum_bytes)
        except FileNotFoundError:
            return None
