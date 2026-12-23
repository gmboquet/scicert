import re

from .errors import require

_INFORMATION_LABEL = re.compile(r"Public|(?:Observed|Calibration|Latent):[A-Za-z0-9_.-]+")

def information(labels):
    require(type(labels) is list and all(type(x) is str and _INFORMATION_LABEL.fullmatch(x) for x in labels),'INFORMATION_TYPE')
    require(len(labels)==len(set(labels)),'DUPLICATE_INFORMATION')
    return frozenset(x for x in labels if x!='Public')
def allowed(actual,permitted):
    require(actual<=information(permitted),'INFORMATION_FLOW','Forbidden information influences procedure')
