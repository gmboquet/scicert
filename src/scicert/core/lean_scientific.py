"""Proof-polymorphic scientific inference over shared proposition meanings."""
from .errors import require
from .lean_numeric import qsource,vector_source
from ..numerics.rational import rational,format_q


def elaborate(replay,reference):
    v=replay.v;d=replay.denote;p=v.payload(reference);rule=p['rule'];w=p['witness'];real=lambda q:d.real(format_q(q));payload=v.payload
    if rule=='linear-residual/v1':
        source,_=replay.canonical(w['stability']);meta=v.result(w['stability']).metadata;M=payload(w['model']);A,n=d.matrix(M['operator']);candidate=d.vector(w['candidate']);rhs=d.vector(w['rhs']);s=meta['lower'];r=rational(w['residual_upper']);e=v.result(reference).metadata['error'];sq=qsource(format_q(s));rq=qsource(format_q(r));eq=qsource(format_q(e))
        return f'''  have stable : SciCert.Composition.Stable {A}.A {real(s)} := {source}
  have residualQ : (∑ i : Fin {n}, ({rhs}.vq i-∑ j, {A}.Aq i j*{candidate}.vq j)^2) ≤ {rq}^2 := by decide +kernel
  have residual : SciCert.MatrixBounds.squareNorm (fun i ↦ {rhs}.value i-SciCert.MatrixBounds.applyMatrix {A}.A {candidate}.value i) ≤ {real(r)}^2 := by
    simp only [SciCert.MatrixBounds.squareNorm,SciCert.MatrixBounds.applyMatrix,{rhs}.value,{A}.A,{candidate}.value]
    have lifted : (((∑ i : Fin {n}, ({rhs}.vq i-∑ j, {A}.Aq i j*{candidate}.vq j)^2):ℚ):ℝ) ≤ (({rq}^2:ℚ):ℝ) := Rat.cast_le.mpr residualQ
    simpa only [Rat.cast_sum,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow] using lifted
  have nonnegative : (0:ℝ) ≤ {real(r)} := by exact_mod_cast (show (0:ℚ) ≤ {rq} by decide +kernel)
  have budget : {real(r)}/{real(s)} ≤ {real(e)} := by exact_mod_cast (show {rq}/{sq} ≤ {eq} by decide +kernel)
  refine ⟨SciCert.Composition.unique_solution {A}.A {real(s)} stable {rhs}.value,?_⟩
  intro u solution
  exact (SciCert.Composition.residual_error {A}.A {real(s)} {real(r)} stable nonnegative u {candidate}.value {rhs}.value solution residual).trans budget'''
    if rule=='coordinate-qoi/v1':
        source,_=replay.canonical(w['solution_bound']);meta=v.result(w['solution_bound']).metadata;M=payload(w['model']);A,n=d.matrix(M['operator']);candidate=d.vector(w['candidate']);e=rational(w['error_upper']);old=meta['error'];index=f'(⟨{w["coordinate"]},by decide +kernel⟩:Fin {n})'
        return f'''  have vectorBound := {source}
  refine ⟨vectorBound.1,?_⟩
  intro u solution
  have coordinate := SciCert.Composition.coordinate_of_norm u {candidate}.value {real(old)} (vectorBound.2 u solution) {index}
  have budget : {real(old)} ≤ {real(e)} := by exact_mod_cast (show {qsource(format_q(old))} ≤ {qsource(format_q(e))} by decide +kernel)
  exact coordinate.trans budget'''
    if rule=='bernoulli-enclosure/v1':
        source,_=replay.canonical(w['qoi_bound']);meta=v.result(w['qoi_bound']).metadata;M=payload(w['model']);model,n=d.model(w['model']);A,_=d.matrix(M['operator']);rhs=d.vector(M['rhs_coefficient']);candidate=d.vector(w['candidate_coefficient']);j=M['coordinate'];value=rational(payload(w['candidate_coefficient'])['values'][j]);e=rational(w['error_upper']);old=meta['error'];a=rational(M['output_range']['lower']);b=rational(M['output_range']['upper'])
        body=f'''  have coordinateBound := {source}
  have distance : |{model}.q-{real(value)}| ≤ {real(e)} := by
    have base := coordinateBound.2 {model}.unit {model}.unit_solution
    have budget : {real(old)} ≤ {real(e)} := by exact_mod_cast (show {qsource(format_q(old))} ≤ {qsource(format_q(e))} by decide +kernel)
    exact base.trans budget
  have zeroRange : {real(a)} ≤ 0 ∧ (0:ℝ) ≤ {real(b)} := by
    constructor
    · exact_mod_cast (show {qsource(format_q(a))} ≤ (0:ℚ) by decide +kernel)
    · exact_mod_cast (show (0:ℚ) ≤ {qsource(format_q(b))} by decide +kernel)
  have range : {real(a)} ≤ {model}.q ∧ {model}.q ≤ {real(b)} := by
'''
        if a<=value-e and value+e<=b:
            body+=f'''    have close := abs_le.mp distance
    have left : {real(a)} ≤ {real(value)}-{real(e)} := by exact_mod_cast (show {qsource(format_q(a))} ≤ {qsource(format_q(value))}-{qsource(format_q(e))} by decide +kernel)
    have right : {real(value)}+{real(e)} ≤ {real(b)} := by exact_mod_cast (show {qsource(format_q(value))}+{qsource(format_q(e))} ≤ {qsource(format_q(b))} by decide +kernel)
    constructor <;> linarith
'''
        else:
            from ..numerics.spd import exact_solve
            solved=exact_solve(v.matrix(M['operator']),v.vector(M['rhs_coefficient']));name=f'IRRange{len(d.declarations)}';d.declarations.append(vector_source(name,[format_q(x) for x in solved],n))
            body+=f'''    have rationalSolution : ∀ i : Fin {n}, (∑ j, {A}.Aq i j*{name} j) = {rhs}.vq i := by decide +kernel
    have solution : SciCert.MatrixBounds.applyMatrix {A}.A (fun i ↦ ({name} i:ℝ)) = {rhs}.value := by
      funext i
      have lifted := congrArg (fun z : ℚ ↦ (z:ℝ)) (rationalSolution i)
      simpa only [SciCert.MatrixBounds.applyMatrix,{A}.A,{rhs}.value,Rat.cast_sum,Rat.cast_mul] using lifted
    have identity : {model}.unit = fun i ↦ ({name} i:ℝ) := by
      obtain ⟨u,hu,unique⟩ := {model}.unique
      exact (unique _ {model}.unit_solution).trans (unique _ solution).symm
    rw [{model}.q,identity]
    constructor
    · change {real(a)} ≤ ({name} {model}.coordinate:ℝ)
      exact_mod_cast (show {qsource(format_q(a))} ≤ {name} {model}.coordinate by decide +kernel)
    · change ({name} {model}.coordinate:ℝ) ≤ {real(b)}
      exact_mod_cast (show {name} {model}.coordinate ≤ {qsource(format_q(b))} by decide +kernel)
'''
        body+=f'''  refine ⟨?_,zeroRange,range,?_⟩
  · intro bit u solution
    exact SciCert.ModelMean.bit_coordinate {A}.A {model}.sq {model}.s_positive {model}.symmetric {model}.dominant {rhs}.value {model}.unit u {model}.unit_solution bit solution {model}.coordinate
  · exact SciCert.Procedure.bit_enclosure {model}.q {real(a)} {real(b)} {real(value)} {real(e)} range.1 range.2 distance'''
        return body
    if rule=='bounded-mean/v1':
        enclosure,_=replay.canonical(w['pointwise_enclosure']);tail,_=replay.canonical(w['tail']);tailmeta=v.result(w['tail']).metadata;P,E,M,model,n=d.procedure(w['procedure']);N=E['sample_count'];a=rational(M['output_range']['lower']);b=rational(M['output_range']['upper']);h=rational(P['radius']);delta=rational(P['failure_upper']);num=rational(P['numerical_bound']);z=tailmeta['argument'];lower=tailmeta['lower']
        return f'''  have range := {enclosure}
  have exponential := {tail}
  have tailWitness : 2/{real(delta)} ≤ Real.exp (2*{N}*{real(h)}^2/({real(b)}-{real(a)})^2) := by
    have bound : 2/{real(delta)} ≤ {real(lower)} := by exact_mod_cast (show 2/{qsource(format_q(delta))} ≤ {qsource(format_q(lower))} by decide +kernel)
    have argument : {real(z)} = 2*{N}*{real(h)}^2/({real(b)}-{real(a)})^2 := by exact_mod_cast (show {qsource(format_q(z))} = 2*{N}*{qsource(format_q(h))}^2/({qsource(format_q(b))}-{qsource(format_q(a))})^2 by decide +kernel)
    exact (bound.trans exponential).trans_eq (congrArg Real.exp argument)
  apply SciCert.Procedure.mean_coverage {N} (by decide +kernel) {model}.q {real(a)} {real(b)} {real(num)} {real(h)} {real(delta)}
  · exact_mod_cast (show {qsource(format_q(a))} < {qsource(format_q(b))} by decide +kernel)
  · exact range.2.1.1
  · exact range.2.1.2
  · exact range.2.2.1.1
  · exact range.2.2.1.2
  · exact_mod_cast (show (0:ℚ) ≤ {qsource(format_q(h))} by decide +kernel)
  · exact_mod_cast (show (0:ℚ) < {qsource(format_q(delta))} by decide +kernel)
  · exact tailWitness'''
    if rule=='physical-transport/v1':
        coverage,_=replay.canonical(w['coverage']);P,E,M,model,n=d.procedure(w['procedure']);N=E['sample_count'];assumption=payload(w['discrepancy']);claim=payload(assumption['statement'])['proposition'];target=d.target(claim['args'][1]['value']);delta=rational(P['failure_upper']);discrepancy=rational(w['discrepancy_upper']);a=d.real(M['output_range']['lower']);b=d.real(M['output_range']['upper']);radius=d.real(P['radius'])
        return f'''  intro θ trace
  exact SciCert.PhysicalDecision.transport (SciCert.Bernoulli.law {N} θ)
    (SciCert.Procedure.intervalLower trace {a} {radius}) (SciCert.Procedure.intervalUpper trace {b} {radius})
    (θ.val*{model}.q) ({target} θ) {real(discrepancy)} {real(delta)}
    ({replay.hypothesis(w['discrepancy']['digest'])} θ) ({coverage} θ trace)'''
    if rule=='false-accept/v1':
        coverage,source_statement=replay.canonical(w['coverage']);source=source_statement['proposition'];physical=source['symbol']=='physical_mean_coverage/v1';P,E,M,model,n=d.procedure(source['args'][0 if physical else 1]['value']);N=E['sample_count'];target=d.target(source['args'][1]['value']) if physical else f'(fun θ : SciCert.Bernoulli.Parameter ↦ θ.val*{model}.q)';discrepancy=source['args'][2]['value']['value'] if physical else '0/1';a=d.real(M['output_range']['lower']);b=d.real(M['output_range']['upper']);radius=d.real(P['radius']);threshold=d.real(w['threshold']);delta=d.real(P['failure_upper'])
        return f'''  intro θ trace
  have bound := SciCert.Analysis.false_acceptance_bound (SciCert.Bernoulli.law {N} θ)
    (fun ω ↦ SciCert.Procedure.intervalLower trace {a} {radius} ω-{d.real(discrepancy)})
    (fun ω ↦ SciCert.Procedure.intervalUpper trace {b} {radius} ω+{d.real(discrepancy)})
    ({target} θ) {threshold} {delta} (by simpa only [sub_zero,add_zero] using ({coverage} θ trace))
  exact bound'''
    require(False,'UNRESOLVED_OBLIGATION','No scientific inference template for this rule')
