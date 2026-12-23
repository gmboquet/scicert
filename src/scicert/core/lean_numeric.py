"""Owned templates for numerical theorem reconstruction.

Only bounded integer/rational data enter generated source. No producer expression,
import, tactic, path or executable callback can enter this template.
"""
from .errors import require
from ..numerics.rational import rational

def qsource(token):
    q=rational(token);return f'(({q.numerator} : ℚ) / ({q.denominator} : ℚ))'
def vector_source(name,values,n):
    cases='\n'.join(f'  | {i} => {qsource(v)}' for i,v in enumerate(values))
    return f'def {name} (i : Fin {n}) : ℚ :=\n  match i.val with\n{cases}\n  | _ => 0\n'

def reconstruct(verifier,root):
    from .lean_logical import reconstruct as replay
    return replay(verifier,root)


def reconstruct_primitive(verifier,root):
    require(root['kind']=='certificate','UNRESOLVED_OBLIGATION')
    p=verifier.payload(root);rule=p['rule'];w=p['witness']
    require(rule in ['spd-gershgorin/v1','exp-lower/v1','nonempty-bernoulli/v1'],'UNRESOLVED_OBLIGATION','Only closed arithmetic/witness constructors are primitive leaves')
    header="""import SciCert.MatrixBounds
import Mathlib.Data.Rat.BigOperators
open scoped BigOperators
namespace SciCertReplay
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
"""
    if rule=='nonempty-bernoulli/v1':
        theta=qsource(w['parameter_witness'])
        return header+f'''
def theta : ℚ := {theta}
theorem certified : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 := by
  refine ⟨(theta:ℝ),?_,?_⟩
  · exact_mod_cast (show (0:ℚ) ≤ theta by decide +kernel)
  · exact_mod_cast (show theta ≤ (1:ℚ) by decide +kernel)
#print axioms certified
end SciCertReplay
'''
    if rule=='exp-lower/v1':
        z=qsource(w['argument']);lower=qsource(w['lower']);degree=w['degree']
        return header+f'''
def zq : ℚ := {z}
def lowerq : ℚ := {lower}
lemma rational_series : lowerq ≤ ∑ k ∈ Finset.range ({degree}+1), zq^k / (k.factorial:ℚ) := by decide +kernel
theorem certified : (lowerq:ℝ) ≤ Real.exp (zq:ℝ) := by
  apply SciCert.Analysis.taylor_exp_lower (zq:ℝ) (lowerq:ℝ) {degree}
  · exact_mod_cast (show (0:ℚ) ≤ zq by decide +kernel)
  · have lifted : (lowerq:ℝ) ≤ ((∑ k ∈ Finset.range ({degree}+1), zq^k / (k.factorial:ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr rational_series
    simpa only [Rat.cast_sum,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast] using lifted
#print axioms certified
end SciCertReplay
'''
    matrix=w['matrix'];stability=w['stability_lower']
    a=verifier.payload(matrix);n=verifier.payload(a['space'])['dimension'];require(n>0,'SHAPE')
    entries=[]
    for i in range(n):
        for k in range(a['rows'][i],a['rows'][i+1]):entries.append(f'  | {i}, {a["columns"][k]} => {qsource(a["values"][k])}')
    source='''import SciCert.MatrixBounds
import Mathlib.Data.Rat.BigOperators
open scoped BigOperators
open SciCert.MatrixBounds
namespace SciCertReplay
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
'''
    source+=f'def Aq (i j : Fin {n}) : ℚ :=\n  match i.val, j.val with\n'+ '\n'.join(entries)+'\n  | _, _ => 0\n'
    source+=f'''def A (i j : Fin {n}) : ℝ := (Aq i j : ℝ)
def sq : ℚ := {qsource(stability)}
lemma rational_symmetry : ∀ i j : Fin {n}, Aq i j = Aq j i := by decide +kernel
lemma rational_dominance : ∀ i : Fin {n}, sq + ∑ j, |if i=j then (0:ℚ) else Aq i j| ≤ Aq i i := by decide +kernel
lemma symmetric : ∀ i j : Fin {n}, A i j = A j i := by
  intro i j
  change (Aq i j : ℝ) = (Aq j i : ℝ)
  exact_mod_cast rational_symmetry i j
lemma dominant : ∀ i : Fin {n}, (sq:ℝ) + ∑ j, |off A i j| ≤ A i i := by
  intro i
  unfold off A
  have lifted : (((sq + ∑ j, |if i=j then (0:ℚ) else Aq i j|) : ℚ) : ℝ) ≤ (Aq i i : ℝ) := Rat.cast_le.mpr (rational_dominance i)
  simpa only [Rat.cast_add,Rat.cast_sum,Rat.cast_abs,apply_ite,Rat.cast_zero] using lifted
lemma s_positive : (0:ℝ) < sq := by
  exact_mod_cast (show (0:ℚ) < sq by decide +kernel)
'''
    source+=f'''theorem certified : ∀ x : Fin {n} → ℝ,
    (sq:ℝ)^2 * squareNorm x ≤ squareNorm (applyMatrix A x) :=
  squared_stability A sq s_positive symmetric dominant
#print axioms certified
end SciCertReplay
'''
    return source
