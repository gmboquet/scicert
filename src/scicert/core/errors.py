"""Stable diagnostics shared by every ingress and verification interface."""
from dataclasses import dataclass, asdict

RESOURCE_CODES = {'BYTE_LIMIT','DEPTH_LIMIT','STRING_LIMIT','INTEGER_LIMIT','RESOURCE_LIMIT','TIME_LIMIT','ARITHMETIC_LIMIT'}
OPEN_CODES = {'OPEN_GUARD','MISSING_WARRANT','UNRESOLVED_OBLIGATION'}

class VerificationError(Exception):
    def __init__(self, code: str, message: str = '', path: str = ''):
        self.code, self.message, self.path = code, message or code, path
        super().__init__(f'{code}: {self.message}')
    @property
    def status(self):
        if self.code in RESOURCE_CODES:return 'RESOURCE_LIMIT'
        if self.code.startswith('UNSUPPORTED'):return 'UNSUPPORTED'
        if self.code in OPEN_CODES:return 'OPEN'
        return 'INVALID'
    def diagnostic(self):return {'code':self.code,'message':self.message,'path':self.path}

def require(condition, code, message='', path=''):
    if not condition:raise VerificationError(code,message,path)
