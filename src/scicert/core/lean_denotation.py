"""Owned scientific proposition interpretation for logical proof reconstruction.

Every source identifier is generated here. Producer strings are never Lean code.
Units/effects/nominal indices remain checked by the explicit host semantic bridge.
"""
from fractions import Fraction as Q
from .errors import require
from .lean_numeric import qsource,vector_source
from .types import type_key
from .codec import digest
from ..numerics.rational import rational,format_q


class Denotation:
    def __init__(self,verifier):
        self.v=verifier;self.declarations=[];self.matrices={};self.vectors={};self.models={};self.claims={};self.events={};self.fresh=0
        targets=sorted(k for k,o in verifier.graph.objects.items() if o['kind']=='physical-target')
        self.targets={key:i for i,key in enumerate(targets)}
        self.world=f'(Fin {len(targets)} → SciCert.Bernoulli.Parameter → ℝ)'
    def payload(self,reference):return self.v.payload(reference)
    def real(self,token):return f'(({qsource(token)} : ℚ) : ℝ)'
    def variable(self):
        name=f'x{self.fresh}';self.fresh+=1;return name
    def ty(self,ty):
        self.v.budget.tick();key=type_key(ty);tag=key[0]
        if tag=='quantity':return 'ℝ'
        if tag=='bool':return 'Bool'
        if tag=='nat':return 'ℕ'
        if tag=='index':return f'Fin {key[1]}'
        if tag=='vector':return f'(Fin {key[1]} → ℝ)'
        if tag=='interval':return 'SciCert.Semantics.Interval'
        require(False,'UNRESOLVED_OBLIGATION','No Lean interpretation for this type')
    def term(self,term,context):
        self.v.budget.tick();tag=term['tag']
        if tag=='literal':return self.real(term['value'])
        if tag=='bool':return 'true' if term['value'] else 'false'
        if tag=='nat':return str(term['value'])
        if tag=='var':return context[term['index']]
        op=term['symbol'];parts=[self.term(t,context) for t in term['args']]
        if op in ['q.add/v1','q.sub/v1','q.mul/v1','q.div/v1']:
            return f'({parts[0]} '+{'q.add/v1':'+','q.sub/v1':'-','q.mul/v1':'*','q.div/v1':'/'}[op]+f' {parts[1]})'
        if op=='q.le/v1':return f'(@decide ({parts[0]} ≤ {parts[1]}) (Classical.propDecidable _))'
        if op=='if/v1':return f'(if {parts[0]} then {parts[1]} else {parts[2]})'
        require(False,'UNRESOLVED_OBLIGATION','No Lean interpretation for this primitive')
    def matrix(self,reference):
        key=reference['digest']
        if key in self.matrices:return self.matrices[key]
        p=self.payload(reference);n=self.payload(p['space'])['dimension'];name=f'IRMatrix{len(self.matrices)}';self.matrices[key]=(name,n)
        entries=[]
        for i in range(n):
            for k in range(p['rows'][i],p['rows'][i+1]):
                self.v.budget.tick();entries.append(f'  | {i}, {p["columns"][k]} => {qsource(p["values"][k])}')
        self.declarations.append(f'namespace {name}\ndef Aq (i j : Fin {n}) : ℚ :=\n  match i.val,j.val with\n'+'\n'.join(entries)+'\n  | _,_ => 0\n'+f'def A (i j : Fin {n}) : ℝ := (Aq i j:ℝ)\nend {name}\n')
        return name,n
    def vector(self,reference):
        key=reference['digest']
        if key in self.vectors:return self.vectors[key]
        p=self.payload(reference);n=self.payload(p['space'])['dimension'];name=f'IRVector{len(self.vectors)}';self.vectors[key]=name
        self.declarations.append(f'namespace {name}\n'+vector_source('vq',p['values'],n)+f'def value (i : Fin {n}) : ℝ := (vq i:ℝ)\nend {name}\n');return name
    def model(self,reference):
        key=reference['digest']
        if key in self.models:return self.models[key]
        p=self.payload(reference);matrix,n=self.matrix(p['operator']);rhs=self.vector(p['rhs_coefficient']);name=f'IRModel{len(self.models)}';self.models[key]=(name,n)
        A=self.v.matrix(p['operator']);margins=[]
        for i in range(n):
            diagonal=Q(0);off=Q(0)
            for k in range(A.rows[i],A.rows[i+1]):
                if A.columns[k]==i:diagonal=A.values[k]
                else:off=self.v.budget.fraction(off+abs(A.values[k]))
            margins.append(diagonal-off)
        lower=min(margins);require(lower>0,'UNRESOLVED_OBLIGATION','Scientific mean interpretation needs a positive model well-posedness witness');A.stability(lower)
        s=qsource(format_q(lower));coordinate=p['coordinate']
        self.declarations.append(f'''namespace {name}
open SciCert.MatrixBounds
def sq : ℚ := {s}
lemma s_positive : (0:ℝ) < sq := by exact_mod_cast (show (0:ℚ) < sq by decide +kernel)
lemma rational_symmetry : ∀ i j : Fin {n}, {matrix}.Aq i j = {matrix}.Aq j i := by decide +kernel
lemma rational_dominance : ∀ i : Fin {n}, sq + ∑ j, |if i=j then (0:ℚ) else {matrix}.Aq i j| ≤ {matrix}.Aq i i := by decide +kernel
lemma symmetric : ∀ i j : Fin {n}, {matrix}.A i j = {matrix}.A j i := by
  intro i j
  change ({matrix}.Aq i j:ℝ) = ({matrix}.Aq j i:ℝ)
  exact_mod_cast (rational_symmetry i j)
lemma dominant : ∀ i : Fin {n}, (sq:ℝ) + ∑ j, |off {matrix}.A i j| ≤ {matrix}.A i i := by
  intro i
  unfold off {matrix}.A
  have lifted : (((sq + ∑ j, |if i=j then (0:ℚ) else {matrix}.Aq i j|):ℚ):ℝ) ≤ ({matrix}.Aq i i:ℝ) :=
    Rat.cast_le.mpr (rational_dominance i)
  simpa only [Rat.cast_add,Rat.cast_sum,Rat.cast_abs,apply_ite,Rat.cast_zero] using lifted
lemma unique : ∃! u : Fin {n} → ℝ, applyMatrix {matrix}.A u = {rhs}.value :=
  unique_solution {matrix}.A sq s_positive symmetric dominant {rhs}.value
noncomputable def unit : Fin {n} → ℝ := Classical.choose unique.exists
lemma unit_solution : applyMatrix {matrix}.A unit = {rhs}.value :=
  Classical.choose_spec unique.exists
def coordinate : Fin {n} := ⟨{coordinate},by decide +kernel⟩
noncomputable def q : ℝ := unit coordinate
end {name}
''');return name,n
    def procedure(self,reference):
        p=self.payload(reference);experiment=self.payload(p['experiment']);model=self.payload(experiment['model']);name,n=self.model(experiment['model'])
        return p,experiment,model,name,n
    def target(self,reference):return f'(targets ⟨{self.targets[reference["digest"]]},by decide +kernel⟩)'
    def event(self,reference):
        key=reference['digest']
        if key in self.events:return self.events[key]
        from .events import event_statements
        p=self.payload(reference);E=self.payload(p['experiment']);N=E['sample_count']
        # Only the parameter/observation contexts are used here. The procedure
        # argument has no role in either binder type.
        expected_scope,expected_predicate=event_statements(self.v.graph,p['experiment'],None)
        scope=self.payload(p['parameter_scope']);predicate=self.payload(p['predicate'])
        require(scope['context']==expected_scope['context'] and predicate['context']==expected_predicate['context'],'UNRESOLVED_OBLIGATION','An event must bind its exact experiment parameter and observation contexts')
        name=f'IREvent{len(self.events)}';self.events[key]=(name,N)
        parameter=self.proposition(scope['proposition'],['θ.val']);good=self.proposition(predicate['proposition'],['(SciCert.Semantics.encode ω)','θ.val'])
        self.declarations.append(f'''noncomputable def {name}Scope (targets : {self.world}) (θ : SciCert.Bernoulli.Parameter) : Prop := {parameter}
noncomputable def {name}Good (targets : {self.world}) (θ : SciCert.Bernoulli.Parameter) (ω : Fin {N} → Bool) : Prop := {good}
''');return name,N
    def claim(self,reference):
        return self.claim_payload(self.payload(reference),reference['digest'])
    def claim_payload(self,payload,key=None):
        key=key or 'normalized:'+digest(payload)
        if key in self.claims:return self.claims[key]
        name=f'IRClaim{len(self.claims)}';self.claims[key]=name;p=payload;context=[];binders=[]
        for binder in reversed(p['context']):
            variable=self.variable();binders.append(f'∀ {variable} : {self.ty(binder["type"])}, ');context.insert(0,variable)
        meaning=''.join(binders)+self.proposition(p['proposition'],context)
        self.declarations.append(f'noncomputable def {name} (targets : {self.world}) : Prop := {meaning}\n');return name
    def proposition(self,p,context):
        self.v.budget.tick();tag=p['tag']
        if tag in ['true','false']:return tag.title()
        if tag in ['forall','exists']:
            name=self.variable();body=self.proposition(p['body'],[name]+list(context));quantifier='∀' if tag=='forall' else '∃'
            return f'({quantifier} {name} : {self.ty(p["binder"]["type"])}, {body})'
        if tag in ['and','or']:
            items=[self.proposition(c,context) for c in p['items']];out='True' if tag=='and' else 'False'
            for item in reversed(items):out=f'({item} '+('∧' if tag=='and' else '∨')+f' {out})'
            return out
        if tag=='implies':return f'({self.proposition(p["premise"],context)} → {self.proposition(p["conclusion"],context)})'
        symbol=p['symbol'];args=p['args'];obj=lambda i:args[i]['value'];value=lambda i:self.term(args[i]['value'],context)
        if symbol=='matrix_stable/v1':
            A,n=self.matrix(obj(0));s=value(1)
            return f'((0:ℝ)<{s} ∧ ∀ x : Fin {n} → ℝ, {s}^2 * SciCert.MatrixBounds.squareNorm x ≤ SciCert.MatrixBounds.squareNorm (SciCert.MatrixBounds.applyMatrix {A}.A x))'
        if symbol in ['vector_error/v1','qoi_error/v1']:
            model=self.payload(obj(0));A,n=self.matrix(model['operator']);candidate=self.vector(obj(1));rhs=self.vector(obj(2));e=value(len(args)-1)
            error=f'Real.sqrt (SciCert.MatrixBounds.squareNorm (fun i ↦ u i - {candidate}.value i))' if symbol=='vector_error/v1' else f'|u {self.index(args[3]["value"],context,n)} - {candidate}.value {self.index(args[3]["value"],context,n)}|'
            return f'((∃! u : Fin {n} → ℝ, SciCert.MatrixBounds.applyMatrix {A}.A u={rhs}.value) ∧ ∀ u : Fin {n} → ℝ, SciCert.MatrixBounds.applyMatrix {A}.A u={rhs}.value → {error} ≤ {e})'
        if symbol=='exp_lower/v1':return f'({value(1)} ≤ Real.exp {value(0)})'
        if symbol=='parameter_class_nonempty/v1':return '(∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1)'
        if symbol=='parameter_in_class/v1':return f'((0:ℝ) ≤ {value(1)} ∧ {value(1)} ≤ (1:ℝ))'
        if symbol=='mean_discrepancy/v1':
            m,n=self.model(obj(0));return f'(SciCert.Semantics.discrepancy {m}.q {self.target(obj(1))} {value(2)})'
        if symbol in ['mean_coverage/v1','physical_mean_coverage/v1','coverage_membership/v1']:
            P,E,M,name,n=self.procedure(obj(1 if symbol in ['mean_coverage/v1','coverage_membership/v1'] else 0));N=E['sample_count']
            common=f'{N} {name}.q {self.real(M["output_range"]["lower"])} {self.real(M["output_range"]["upper"])} {self.real(P["numerical_bound"])} {self.real(P["radius"])}'
            if symbol=='mean_coverage/v1':return f'(SciCert.Semantics.meanCoverage {common} {self.real(P["failure_upper"])})'
            if symbol=='physical_mean_coverage/v1':return f'(SciCert.Semantics.physicalCoverage {common} {self.target(obj(1))} {value(2)} {self.real(P["failure_upper"])})'
            return f'(SciCert.Semantics.membership {common} {value(2)} {value(3)})'
        if symbol=='pointwise_enclosure/v1':
            M=self.payload(obj(0));name,n=self.model(obj(0));A,_=self.matrix(M['operator']);rhs=self.vector(M['rhs_coefficient']);candidate=self.vector(obj(1));e=value(2);a=self.real(M['output_range']['lower']);b=self.real(M['output_range']['upper']);j=f'{name}.coordinate';q=f'{name}.q'
            return f'''((∀ bit : Bool, ∀ u : Fin {n} → ℝ, SciCert.MatrixBounds.applyMatrix {A}.A u=(fun i ↦ (cond bit (1:ℝ) 0)*{rhs}.value i) → u {j}=SciCert.Bernoulli.output {q} bit) ∧
  ({a} ≤ 0 ∧ (0:ℝ) ≤ {b}) ∧ ({a} ≤ {q} ∧ {q} ≤ {b}) ∧
  (∀ bit : Bool, SciCert.Procedure.bitLower {a} ({candidate}.value {j}) {e} bit ≤ SciCert.Bernoulli.output {q} bit ∧ SciCert.Bernoulli.output {q} bit ≤ SciCert.Procedure.bitUpper {b} ({candidate}.value {j}) {e} bit))'''
        if symbol=='false_acceptance_upper/v1':
            claim=self.payload(self.payload(obj(0))['conclusion'])['proposition'];physical=claim['symbol']=='physical_mean_coverage/v1';P,E,M,name,n=self.procedure(claim['args'][0 if physical else 1]['value']);N=E['sample_count']
            target=self.target(claim['args'][1]['value']) if physical else f'(fun θ : SciCert.Bernoulli.Parameter ↦ θ.val*{name}.q)';d=self.term(claim['args'][2]['value'],[]) if physical else '(0:ℝ)'
            return f'(SciCert.Semantics.falseAcceptance {N} {name}.q {self.real(M["output_range"]["lower"])} {self.real(M["output_range"]["upper"])} {self.real(P["numerical_bound"])} {self.real(P["radius"])} {target} {d} {value(1)} {value(2)})'
        if symbol in ['event_failure_upper/v1','joint_event_failure_upper/v1','event_inclusion/v1']:
            events=[self.event(obj(i)) for i in range(len(args)-(0 if symbol=='event_inclusion/v1' else 1))];N=events[0][1];names=[e[0] for e in events];scope=f'{names[0]}Scope targets θ'
            if symbol=='event_inclusion/v1':return f'(∀ θ : SciCert.Bernoulli.Parameter, {scope} → ∀ ω : Fin {N} → Bool, {names[0]}Good targets θ ω → {names[1]}Good targets θ ω)'
            if symbol=='event_failure_upper/v1':failure=f'{{ω | ¬ {names[0]}Good targets θ ω}}'
            else:failure=f'(⋃ i : Fin {len(names)}, (![ '+', '.join(f'{{ω | ¬ {name}Good targets θ ω}}' for name in names)+' ] i))'
            return f'(∀ θ : SciCert.Bernoulli.Parameter, {scope} → (SciCert.Bernoulli.law {N} θ).real {failure} ≤ {value(len(args)-1)})'
        require(False,'UNRESOLVED_OBLIGATION','No admitted proposition interpretation for this predicate')
    def index(self,term,context,n):
        if term['tag']=='nat':return f'(⟨{term["value"]},by decide +kernel⟩:Fin {n})'
        return self.term(term,context)
