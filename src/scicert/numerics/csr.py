from fractions import Fraction
from ..core.errors import require
from ..core.budget import Budget
from .rational import rational

class CSR:
    def __init__(self,n,rows,columns,values,budget=None):
        self.budget=budget or Budget();self.n=n
        require(type(n) is int and n>0,'SHAPE')
        require(type(rows) is list,'CSR_POINTERS')
        # Validate the same arrays that subsequent operations consume.
        rows = rows.copy()
        require(len(rows)==n+1 and all(type(i) is int for i in rows),'CSR_POINTERS')
        require(type(columns) is list and type(values) is list,'CSR_LENGTH')
        columns, values = columns.copy(), values.copy()
        require(len(columns)==len(values),'CSR_LENGTH')
        require(rows[0]==0 and rows[-1]==len(columns) and all(0<=rows[i]<=rows[i+1] for i in range(n)),'CSR_POINTERS')
        for i in range(n):
            self.budget.tick();part=columns[rows[i]:rows[i+1]]
            require(all(type(j) is int and 0<=j<n for j in part),'CSR_COLUMN')
            require(all(part[j]<part[j+1] for j in range(len(part)-1)),'CSR_ORDER_OR_DUPLICATE')
        self.rows=rows;self.columns=columns;self.values=[self.budget.fraction(rational(v,self.budget.limits.input_integer_bits)) for v in values]
        require(all(v!=0 for v in self.values),'CSR_EXPLICIT_ZERO')
    def entries(self):
        return {(i,self.columns[k]):self.values[k] for i in range(self.n) for k in range(self.rows[i],self.rows[i+1])}
    def apply(self,x,*,budget=None):
        active_budget=budget or self.budget
        require(len(x)==self.n,'VECTOR_LENGTH');out=[]
        for i in range(self.n):
            total=Fraction(0)
            active_budget.tick()
            for k in range(self.rows[i],self.rows[i+1]):total=active_budget.fraction(total+self.values[k]*x[self.columns[k]])
            out.append(total)
        return out
    def stability(self,s):
        require(s>0,'STABILITY_RANGE');entries=self.entries()
        for (i,j),v in entries.items():self.budget.tick();require(entries.get((j,i),Fraction(0))==v,'NOT_SYMMETRIC')
        for i in range(self.n):
            diagonal=Fraction(0);off=Fraction(0)
            for k in range(self.rows[i],self.rows[i+1]):
                j=self.columns[k];v=self.values[k]
                if j==i:diagonal=v
                else:off=self.budget.fraction(off+abs(v))
            require(diagonal-off>=s,'STABILITY_WITNESS')
        return s
