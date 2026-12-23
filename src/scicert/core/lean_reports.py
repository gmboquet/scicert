"""Realized reports consume the same typed proof DAG as mathematical roots."""
from .errors import require
from .lean_numeric import qsource
from ..numerics.rational import rational,format_q


def elaborate(replay,root):
    v=replay.v;d=replay.denote;p=v.payload(root);coverage,_=replay.canonical(p['coverage']);P,E,M,model,dimension=d.procedure(p['procedure']);matrix,_=d.matrix(M['operator']);model_rhs=d.vector(M['rhs_coefficient']);n=E['sample_count'];run=v.payload(p['run']);groups=[];selected={}
    for draw in run['draws']:
        v.budget.tick();bit='true' if rational(draw['input'])==1 else 'false'
        if draw['final']=='FALLBACK':candidate='0/1';error='0/1';proof=None;fallback='true'
        else:
            require(draw['final']=='VERIFIED','DRAW_FINAL_STATUS');attempt=draw['attempts'][draw['selected_attempt']];proof=attempt['certificate'];meta=v.result(proof).metadata
            candidate=v.payload(attempt['candidate'])['values'][M['coordinate']];error=format_q(meta['error']);fallback='false'
            if proof['digest'] not in selected:
                application,_=replay.canonical(proof);selected[proof['digest']]=(application,d.vector(meta['candidate']),d.vector(meta['rhs']))
        record=(draw['input'],bit,candidate,error,fallback,draw['enclosure']['lower'],draw['enclosure']['upper'],None if proof is None else proof['digest'])
        if groups and groups[-1][1]==record:groups[-1]=(groups[-1][0]+1,record)
        else:groups.append((1,record))
    binders=replay.binders(root);arguments=' '.join(['targets']+[replay.hypothesis(a) for a in replay.assumptions(root)])
    source=f'''noncomputable def q : ℝ := {model}.q
def aq : ℚ := {qsource(M['output_range']['lower'])}
def bq : ℚ := {qsource(M['output_range']['upper'])}
def numericalQ : ℚ := {qsource(P['numerical_bound'])}
def radiusQ : ℚ := {qsource(P['radius'])}
def deltaQ : ℚ := {qsource(P['failure_upper'])}
'''
    for i,(_,record) in enumerate(groups):
        raw,bit,candidate,error,fallback,lower,upper,proof=record
        source+=f'''def entry{i} : SciCert.RecordedRun.Entry := {{
  input := {qsource(raw)}, bit := {bit}, candidate := {qsource(candidate)}, error := {qsource(error)},
  fallback := {fallback}, lower := {qsource(lower)}, upper := {qsource(upper)} }}
lemma entry{i}_valid {binders} : SciCert.RecordedRun.Valid q aq bq numericalQ entry{i} := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
'''
        if proof is None:source+='  intro impossible\n  cases impossible\n'
        else:
            application,candidate_vector,rhs=selected[proof]
            source+=f'''  intro _
  have rhs_match : {rhs}.value = (fun j ↦ (cond {bit} (1:ℝ) 0)*{model_rhs}.value j) := by
    funext j
    have rational_match : ∀ j : Fin {dimension}, {rhs}.vq j = (cond {bit} (1:ℚ) 0)*{model_rhs}.vq j := by decide +kernel
    have lifted := congrArg (fun z : ℚ ↦ (z:ℝ)) (rational_match j)
    simpa only [{rhs}.value,{model_rhs}.value,Rat.cast_mul,Rat.cast_one,Rat.cast_zero,cond_true,cond_false] using lifted
  have solution : SciCert.MatrixBounds.applyMatrix {matrix}.A (fun j ↦ (cond {bit} (1:ℝ) 0)*{model}.unit j) = {rhs}.value := by
    rw [SciCert.ModelMean.apply_scaled,{model}.unit_solution]
    exact rhs_match.symm
  have bound := {application}.2 (fun j ↦ (cond {bit} (1:ℝ) 0)*{model}.unit j) solution
  change |(cond {bit} (1:ℝ) 0)*{model}.unit {model}.coordinate-{candidate_vector}.value {model}.coordinate| ≤ {d.real(error)} at bound
  have output_match : (cond {bit} (1:ℝ) 0)*{model}.unit {model}.coordinate = SciCert.Bernoulli.output q {bit} := by
    simp only [q,{model}.q,SciCert.Bernoulli.output,cond_true,cond_false,one_mul,zero_mul]
  have candidate_match : (entry{i}.candidate:ℝ) = {candidate_vector}.value {model}.coordinate := by
    change (entry{i}.candidate:ℝ) = ({candidate_vector}.vq {model}.coordinate:ℝ)
    exact congrArg (fun z : ℚ ↦ (z:ℝ)) (show entry{i}.candidate = {candidate_vector}.vq {model}.coordinate by decide +kernel)
  have error_match : (entry{i}.error:ℝ) = {d.real(error)} :=
    congrArg (fun z : ℚ ↦ (z:ℝ)) (show entry{i}.error = {qsource(error)} by decide +kernel)
  rw [output_match,← candidate_match,← error_match] at bound
  refine ⟨?_,?_,bound⟩
  · exact_mod_cast (show (0:ℚ) ≤ entry{i}.error by decide +kernel)
  · exact_mod_cast (show entry{i}.error ≤ numericalQ by decide +kernel)
'''
    count=len(groups);source+=f'def blocks (i : Fin {count}) : SciCert.RecordedRun.Block :=\n  match i.val with\n'
    for i,(multiplicity,_) in enumerate(groups):source+=f'  | {i} => ⟨{multiplicity},entry{i}⟩\n'
    source+='  | _ => ⟨0,⟨0,false,0,0,true,0,0⟩⟩\n'
    source+=f'''lemma count_matches : (∑ i : Fin {count}, (blocks i).count) = {n} := by decide +kernel
lemma entries_valid {binders} : ∀ i : Fin {count}, SciCert.RecordedRun.Valid q aq bq numericalQ (blocks i).entry := by
  intro i
  fin_cases i
'''
    for i in range(count):source+=f'  · exact entry{i}_valid {arguments}\n'
    source+=f'''noncomputable def recordedTrace {binders} : SciCert.Procedure.Trace {n} q (numericalQ:ℝ) :=
  SciCert.RecordedRun.trace blocks count_matches q aq bq numericalQ (entries_valid {arguments})
noncomputable def recordedData : Fin {n} → Bool := SciCert.RecordedRun.observed blocks count_matches
def reportLowerQ : ℚ := {qsource(p['interval']['lower'])}
def reportUpperQ : ℚ := {qsource(p['interval']['upper'])}
lemma endpoints :
    (∑ i : Fin {count}, ((blocks i).count:ℚ)*(blocks i).entry.lower)/({n}:ℚ)-radiusQ = reportLowerQ ∧
    (∑ i : Fin {count}, ((blocks i).count:ℚ)*(blocks i).entry.upper)/({n}:ℚ)+radiusQ = reportUpperQ := by decide +kernel
lemma reported_interval {binders} :
    SciCert.Procedure.intervalLower (recordedTrace {arguments}) (aq:ℝ) (radiusQ:ℝ) recordedData = (reportLowerQ:ℝ) ∧
    SciCert.Procedure.intervalUpper (recordedTrace {arguments}) (bq:ℝ) (radiusQ:ℝ) recordedData = (reportUpperQ:ℝ) := by
  have formula := SciCert.RecordedRun.report_interval blocks count_matches q aq bq numericalQ radiusQ (entries_valid {arguments})
  exact ⟨formula.1.trans (congrArg (fun z : ℚ ↦ (z:ℝ)) endpoints.1),formula.2.trans (congrArg (fun z : ℚ ↦ (z:ℝ)) endpoints.2)⟩
theorem certified {binders} :
    SciCert.Semantics.meanCoverage {n} q (aq:ℝ) (bq:ℝ) (numericalQ:ℝ) (radiusQ:ℝ) (deltaQ:ℝ) ∧
    (SciCert.Procedure.intervalLower (recordedTrace {arguments}) (aq:ℝ) (radiusQ:ℝ) recordedData = (reportLowerQ:ℝ) ∧
     SciCert.Procedure.intervalUpper (recordedTrace {arguments}) (bq:ℝ) (radiusQ:ℝ) recordedData = (reportUpperQ:ℝ)) :=
  ⟨{coverage},reported_interval {arguments}⟩
#print axioms certified
'''
    return source
