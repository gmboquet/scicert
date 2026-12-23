from fractions import Fraction
from ..core.errors import require

def residual_bound(matrix,candidate,rhs,upper):
    require(upper>=0,'ERROR_BOUND_RANGE');applied=matrix.apply(candidate)
    require(len(rhs)==matrix.n,'VECTOR_LENGTH')
    squared=Fraction(0)
    for b,av in zip(rhs,applied):squared=matrix.budget.fraction(squared+(b-av)**2)
    require(squared<=matrix.budget.fraction(upper**2),'RESIDUAL_WITNESS');return squared

def exact_solve(matrix,rhs,maximum_dimension=64):
    """Small exact solve for range proofs; large solves use producer witnesses."""
    n=matrix.n;require(n<=maximum_dimension,'UNSUPPORTED_EXACT_SOLVE_SIZE')
    entries=matrix.entries();a=[[entries.get((i,j),Fraction(0)) for j in range(n)]+[rhs[i]] for i in range(n)]
    for k in range(n):
        pivot=next((i for i in range(k,n) if a[i][k]!=0),None);require(pivot is not None,'SINGULAR_MATRIX')
        a[k],a[pivot]=a[pivot],a[k];p=a[k][k];a[k]=[matrix.budget.fraction(v/p) for v in a[k]]
        for i in range(n):
            if i!=k:
                p=a[i][k];a[i]=[matrix.budget.fraction(x-p*y) for x,y in zip(a[i],a[k])]
    return [row[-1] for row in a]
