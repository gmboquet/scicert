import CertificateCalculus
import QuantityReflection

namespace SciCert.Scientific.Roots
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims SciCert.Scientific.Predicates

/- Conservative assumption authority propagation through the entire typed
   proposition, including event definitions. A conjunction or quantifier cannot
   hide a physical leaf behind a mathematical category label. -/
def coreMathematical {entries Γ input} : CoreAtom entries Γ input → Bool
  | .physicalCoverage .. | .discrepancy .. => false
  | _ => true
mutual
def mathematical {entries} : {Γ : Context} → {input : Json} → TypedProposition entries Γ input → Bool
  | _,_,.core atom => coreMathematical atom
  | _,_,.truth | _,_,.falsity => true
  | _,_,.conjunction _ children | _,_,.disjunction _ children => mathematicalChildren children
  | _,_,.implication a b => mathematical a && mathematical b
  | _,_,.universal _ _ body | _,_,.existential _ _ body => mathematical body
  | _,_,.falseAcceptance origin _ _ => match origin.claim.kind with | .model => true | .physical .. => false
  | _,_,.eventFailure _ _ scope predicate _ => mathematical scope && mathematical predicate
  | _,_,.eventInclusion _ _ _ _ _ _ _ scope scope' predicate predicate' =>
      mathematical scope && mathematical scope' && mathematical predicate && mathematical predicate'
  | _,_,.jointFailure _ _ scope _ events _ => mathematical scope && mathematicalEvents events

def mathematicalChildren {entries} : {Γ : Context} → {inputs : List Json} → TypedPropositions entries Γ inputs → Bool
  | _,_,.nil => true
  | _,_,.cons head tail => mathematical head && mathematicalChildren tail

def mathematicalEvents {entries} : {experiment : TypedRef "experiment"} → {scope : TypedRef "statement"} →
    {count : Nat} → {references : List (TypedRef "event")} → TypedEvents entries experiment scope count references → Bool
  | _,_,_,_,.nil => true
  | _,_,_,_,.cons _ _ _ _ _ scope predicate tail => mathematical scope && mathematical predicate && mathematicalEvents tail
end

def literalQuantity {Γ unit} (term : CheckedTerm Γ (.quantity unit)) : Bool :=
  match term.input with | .object [("tag",.string "literal"),("unit",_),("value",.string _)] => true | _ => false

def physicalAssumption {entries Γ input} (scope : Graph.Ref) : CoreAtom entries Γ input → Bool
  | .discrepancy _ _ target _ _ bound =>
    if scope = target.raw then
      if literalQuantity bound then
        match reflectQuantity bound with | some q => decide (0 ≤ q.value) | none => false
      else false
    else false
  | _ => false

def physicalProposition {entries Γ input} (scope : Graph.Ref) : TypedProposition entries Γ input → Bool
  | .core atom => physicalAssumption scope atom
  | _ => false

def assumptionAdmissible {entries reference} (view : AssumptionView entries reference) : Bool :=
  if view.object.payload.value.category = "mathematical" then mathematical view.statement.proposition
  else if view.object.payload.value.category = "physical" then
    if view.statement.source.data.context = [] then
      physicalProposition view.object.payload.value.scope view.statement.proposition
    else false
  else false

def CoreProof {entries Γ input} (unique : Graph.UniqueEntries entries) (atom : CoreAtom entries Γ input) : Prop :=
  ∀ world ρ,coreMeaning unique world ρ atom

/- These leaf generators check witnesses against ACTUAL source-typed atoms.
   Only the three implemented methods accept here. Unknown/unimplemented rule
   families return none; general rule-DAG reconstruction remains experimental. -/
def certifyCoreLeaf {entries Γ input} (unique : Graph.UniqueEntries entries) :
    (witness : RuleWitness) → (atom : CoreAtom entries Γ input) → Option (PLift (CoreProof unique atom))
  | .stability matrixRef lower,.matrixStable actual matrix bound => do
    if _reference : matrixRef = actual then
      let reflected ← reflectQuantity bound
      if value : reflected.value = lower.value then
        if positive : 0 < lower.value then
          if symmetric : ∀ i j,matrixDenote matrix i j = matrixDenote matrix j i then
            if dominant : ∀ i,lower.value + ∑ j,|rationalOff (matrixDenote matrix) i j| ≤ matrixDenote matrix i i then
              let stable : MatrixStability matrix := ⟨lower.value,positive,symmetric,dominant⟩
              some ⟨by
                intro world ρ
                change 0 < quantityDenote ρ bound ∧ _
                have denotation := reflected.meaning ρ
                rw [value] at denotation
                rw [denotation]
                exact ⟨by exact_mod_cast positive,matrix_stability_squared stable⟩⟩
            else none
          else none
        else none
      else none
    else none
  | .exponential argument degree lower,.expLower actualArgument actualLower => do
    let reflectedArgument ← reflectQuantity actualArgument
    let reflectedLower ← reflectQuantity actualLower
    if argumentValue : reflectedArgument.value = argument.value then
      if lowerValue : reflectedLower.value = lower.value then
        if _degreeBound : degree ≤ 128 then
          if nonnegative : 0 ≤ argument.value then
            if lowerBound : lower.value ≤ rationalExpLower argument.value degree then
              some ⟨by
                intro world ρ
                change quantityDenote ρ actualLower ≤ Real.exp (quantityDenote ρ actualArgument)
                rw [reflectedArgument.meaning ρ,reflectedLower.meaning ρ,argumentValue,lowerValue]
                apply SciCert.Analysis.taylor_exp_lower _ _ degree
                · exact_mod_cast nonnegative
                · have lifted : (lower.value : ℝ) ≤ (rationalExpLower argument.value degree : ℝ) := by exact_mod_cast lowerBound
                  simpa only [rationalExpLower_cast] using lifted⟩
            else none
          else none
        else none
      else none
    else none
  | .nonempty experiment parameter,.parameterNonempty actual _ =>
    if _reference : experiment = actual then
      if admitted : 0 ≤ parameter.value ∧ parameter.value ≤ 1 then
        some ⟨by intro world ρ; exact ⟨(parameter.value : ℝ),by exact_mod_cast admitted.1,by exact_mod_cast admitted.2⟩⟩
      else none
    else none
  | _,_ => none

def certifyLeafProposition {entries Γ input} (unique : Graph.UniqueEntries entries) (witness : RuleWitness) :
    (proposition : TypedProposition entries Γ input) → Option (PLift (∀ world ρ,propositionMeaning unique world proposition ρ))
  | .core atom => do
    let proof ← certifyCoreLeaf unique witness atom
    some ⟨fun world ρ => proof.down world ρ⟩
  | _ => none

def certifyLeafStatement {entries reference} (unique : Graph.UniqueEntries entries) (witness : RuleWitness)
    (statement : TypedStatement entries reference) : Option (PLift (∀ world,statementMeaning unique statement world)) := do
  let proof ← certifyLeafProposition unique witness statement.proposition
  some ⟨fun world ρ => proof.down world ρ⟩

def certifyPrimitive {entries approval reference} (fuel : Nat) (unique : Graph.UniqueEntries entries)
    (view : CertificateView entries approval reference) : Option (PLift (RuleLemma unique approval view)) :=
  match witness : view.witness with
  | .assume assumptionRef => do
    let assumption ← readAssumption fuel entries assumptionRef
    if _authority : assumptionAdmissible assumption = true then
      if output : view.header.payload.value.conclusion = assumption.object.payload.value.statement then
        some ⟨by
          intro world holds _
          have assumed := holds assumptionRef (by simp only [witness,witnessAssumptions,List.mem_singleton])
          obtain ⟨other,proof⟩ := assumed
          have actual := (assumptionMeaning_coherent unique world other assumption).mp proof
          exact (statementMeaning_refs_equal unique world view.conclusion assumption.statement output).mpr actual⟩
      else none
    else none
  | _ =>
    if _closed : view.conclusion.source.data.context = [] then do
      let proof ← certifyLeafStatement unique view.witness view.conclusion
      some ⟨fun world _ _ => proof.down world⟩
    else none

#print axioms certifyCoreLeaf
#print axioms certifyLeafProposition
#print axioms certifyLeafStatement
#print axioms certifyPrimitive
end SciCert.Scientific.Roots
