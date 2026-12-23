"""Concrete law specialization of the exact affine-model mean theorem.

The law is determined by the model box, independently of numerical candidates.
It denotes Lebesgue U[0,1] coordinates mapped affinely to that box, followed by
independent draws of the entire input vector. It is not an acquisition receipt.
"""
from ..core.budget import Budget
from ..core.codec import canonical, digest
from ..core.errors import require
from ..numerics.affine_family import validate_mean_claim, model_identity

FORMAT = 'scicert-uniform-box-mean-claim/0.1'
LAW = 'continuous-uniform-box/v1'


def validate_claim(claim, budget=None):
    budget = budget or Budget()
    require(type(claim) is dict and set(claim) == {'format', 'base', 'law'}, 'UNIFORM_BOX_FIELDS')
    require(claim['format'] == FORMAT, 'UNIFORM_BOX_FORMAT')
    require(claim['law'] == {'kind': LAW}, 'UNIFORM_BOX_LAW')
    validate_mean_claim(claim['base'], budget)
    return claim


def check_claim(claim, source, budget=None):
    budget = budget or Budget()
    validate_claim(claim, budget)
    require(canonical(claim['base'], budget.limits) == canonical(source, budget.limits),
            'UNIFORM_BOX_PREMISE_BINDING')
    return True


def law_identity(claim, budget=None):
    """Content address the actual ordered coefficient law, not its predictor."""
    budget = budget or Budget()
    validate_claim(claim, budget)
    return digest({'kind': LAW, 'parameter_box': claim['base']['family']['model']['parameter_box']},
                  budget.limits)


def target_identity(claim, budget=None):
    budget = budget or Budget()
    validate_claim(claim, budget)
    return digest({'kind': 'exact-model-expectation/v1',
                   'model': model_identity(claim['base']['family'], budget),
                   'law': law_identity(claim, budget)}, budget.limits)
