import json
from importlib.resources import files
from functools import lru_cache
from jsonschema import Draft202012Validator,validators
from .errors import VerificationError

@lru_cache(maxsize=1)
def schema():return json.loads(files('scicert.spec').joinpath('core.schema.json').read_text())
@lru_cache(maxsize=1)
def validator():
    # Python's bool/int relationship and integral float permissiveness must not leak in.
    checker=Draft202012Validator.TYPE_CHECKER.redefine('integer',lambda _checker,x:type(x) is int)
    cls=validators.extend(Draft202012Validator,type_checker=checker)
    return cls(schema())
def validate_bundle(value):
    error=next(validator().iter_errors(value),None)
    if error is not None:
        path='/'+('/'.join(str(x) for x in error.absolute_path))
        raise VerificationError('SCHEMA_ERROR',f'Failed structural constraint {error.validator}',path)
    return value
