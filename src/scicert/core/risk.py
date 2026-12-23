from fractions import Fraction

from .budget import Budget
from .errors import require


def union(atoms, *, budget=None):
    """Inputs must already have checked probability statements and closures."""
    budget = budget or Budget()
    require(bool(atoms), 'EMPTY_RISK_JOIN')
    first = atoms[0]
    context = (first['experiment'], first['conditioning'], first['parameter_scope'])
    chosen = {}
    for atom in atoms:
        budget.fraction(atom['delta'])
        require((atom['experiment'], atom['conditioning'], atom['parameter_scope']) == context, 'JOINT_LAW_MISMATCH')
        key = atom['event']
        candidate = chosen.get(key)
        if candidate is None or (atom['delta'], atom['certificate']) < (candidate['delta'], candidate['certificate']):
            chosen[key] = atom

    selected = [chosen[key] for key in sorted(chosen)]
    total = Fraction(0)
    for atom in selected:
        total = budget.fraction(min(Fraction(1), total + atom['delta']))
        if total == 1:
            break
    return total, selected
