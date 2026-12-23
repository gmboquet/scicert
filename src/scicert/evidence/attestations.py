"""Ed25519 attestations authenticate a statement's origin, never its truth."""
from ..core.codec import canonical,raw_digest,decode
from ..core.errors import require,VerificationError
DOMAIN=b'scicert-attestation/0.2\0'

def require_independent_reviewer(issuers, signer, *producers):
    """Reject producer review even when one signing key has multiple current issuer IDs."""
    reviewer_key = issuers[signer]["public_key"]
    require(all(producer != signer and
                (producer not in issuers or issuers[producer]["public_key"] != reviewer_key)
                for producer in producers), "PRODUCER_SELF_REGISTRATION")


def signed_message(payload):
    return DOMAIN+canonical({k:payload[k] for k in ['subject','purpose','signer_id','issued_at']}|{'payload_sha256':payload['payload']['sha256']})

def attachment_bytes(reference,attachments):
    require(type(reference) is dict and set(reference)=={'sha256','bytes','media_type'},'ATTACHMENT_FIELDS')
    require(type(reference['bytes']) is int and reference['bytes']>=0,'ATTACHMENT_LENGTH')
    key=reference['sha256'];require(key in attachments,'ATTACHMENT_MISSING',key);raw=attachments[key]
    require(type(raw) is bytes and len(raw)==reference['bytes'] and raw_digest(raw)==key,'ATTACHMENT_MISMATCH');return raw

def attestation_dependencies(payload, issuer):
    """Return the authenticated review authority and detached material identities."""
    signer = payload['signer_id']
    key = issuer['public_key']
    return frozenset({
        signer, 'issuer:' + signer, key, 'issuer-key:' + key,
        payload['payload']['sha256'], payload['signature']['sha256'],
    })

def verify_attestation(payload,attachments,issuers,*,subject,purpose,evaluation_time,max_age=None,withdrawn=()):
    require(type(payload) is dict and set(payload)=={'subject','purpose','signer_id','issued_at','payload','signature'},'ATTESTATION_FIELDS')
    require(type(payload['issued_at']) is int and payload['issued_at']>=0,'ATTESTATION_TIME')
    require(max_age is None or (type(max_age) is int and max_age>=0),'ATTESTATION_TIME')
    require(payload['subject']==subject and payload['purpose']==purpose,'ATTESTATION_SUBJECT')
    require(payload['signer_id'] in issuers,'UNTRUSTED_ISSUER');issuer=issuers[payload['signer_id']]
    require(purpose in issuer['purposes'],'ISSUER_ROLE')
    issued=payload['issued_at'];require(type(evaluation_time) is int and issuer['valid_from']<=issued<=issuer['valid_until'],'ATTESTATION_TIME')
    require(issued<=evaluation_time and (max_age is None or evaluation_time-issued<=max_age),'STALE_ATTESTATION')
    require(payload['subject'] not in withdrawn and
            not attestation_dependencies(payload, issuer).intersection(withdrawn), 'WITHDRAWN_ATTESTATION')
    public_key=issuer['public_key']
    body=attachment_bytes(payload['payload'],attachments);signature=attachment_bytes(payload['signature'],attachments)
    try:
        from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
        from cryptography.exceptions import InvalidSignature
    except ImportError as e:raise VerificationError('UNSUPPORTED_CRYPTO','Install the crypto extra') from e
    try:Ed25519PublicKey.from_public_bytes(bytes.fromhex(issuer['public_key'])).verify(signature,signed_message(payload))
    except (ValueError,InvalidSignature) as e:raise VerificationError('INVALID_SIGNATURE') from e
    return decode(body)

def sign_attestation(builder,private_key,*,subject,purpose,signer_id,issued_at,body):
    require(type(issued_at) is int and issued_at>=0,'ATTESTATION_TIME')
    payload={'subject':subject,'purpose':purpose,'signer_id':signer_id,'issued_at':issued_at,'payload':builder.attachment(canonical(body),'application/json')}
    payload['signature']=builder.attachment(private_key.sign(signed_message(payload)))
    return builder.put('attestation',**payload)
