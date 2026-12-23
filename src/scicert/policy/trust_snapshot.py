from dataclasses import dataclass
import re
from ..core.codec import digest,canonical,decode,read_limited
from ..core.errors import require

def read_trust_snapshot(stream, *, error_code="SNAPSHOT_FIELDS", allow_project_format=False):
    document = read_limited(stream)
    if allow_project_format and type(document) is dict and document.get("format") == "scicert-trust-snapshot/0.1":
        document = {key: value for key, value in document.items() if key != "format"}
    require(type(document) is dict and {"as_of", "expires_at", "issuers"} <= document.keys()
            <= {"as_of", "expires_at", "issuers", "withdrawn", "advisories"}, error_code)
    return TrustSnapshot(**document)


@dataclass(frozen=True,init=False)
class TrustSnapshot:
    """Immutable host-selected trust input; bundle data cannot install issuers."""
    as_of: int
    expires_at: int
    _issuer_bytes: bytes
    withdrawn: frozenset
    advisories: frozenset
    def __init__(self,as_of,expires_at,issuers,withdrawn=frozenset(),advisories=frozenset()):
        require(type(as_of) is int and type(expires_at) is int and 0<=as_of<=expires_at,'SNAPSHOT_TIME')
        require(type(issuers) is dict,'ISSUER_CONFIGURATION')
        allowed={'protocol-commitment','risk-allocation','origin','review','withdrawal'}
        for name,record in issuers.items():
            require(type(name) is str and type(record) is dict and set(record)=={'public_key','purposes','valid_from','valid_until'},'ISSUER_CONFIGURATION')
            require(type(record['public_key']) is str and re.fullmatch('[0-9a-f]{64}',record['public_key']) is not None,'ISSUER_CONFIGURATION')
            require(type(record['purposes']) is list and all(type(x) is str and x in allowed for x in record['purposes']) and len(record['purposes'])==len(set(record['purposes'])),'ISSUER_CONFIGURATION')
            require(type(record['valid_from']) is int and type(record['valid_until']) is int and 0<=record['valid_from']<=record['valid_until'],'ISSUER_CONFIGURATION')
        for values in [withdrawn,advisories]:require(type(values) in [list,tuple,set,frozenset] and all(type(x) is str for x in values),'SNAPSHOT_IDENTITIES')
        object.__setattr__(self,'as_of',as_of);object.__setattr__(self,'expires_at',expires_at);object.__setattr__(self,'_issuer_bytes',canonical(issuers));object.__setattr__(self,'withdrawn',frozenset(withdrawn));object.__setattr__(self,'advisories',frozenset(advisories))
    @property
    def issuers(self):return decode(self._issuer_bytes)
    def fresh(self,now,max_age):
        return all(type(x) is int for x in [now,max_age]) and max_age>=0 and self.as_of<=now<=self.expires_at and now-self.as_of<=max_age
    def identity(self):
        return digest({'as_of':self.as_of,'expires_at':self.expires_at,'issuers':self.issuers,'withdrawn':sorted(self.withdrawn),'advisories':sorted(self.advisories)})
