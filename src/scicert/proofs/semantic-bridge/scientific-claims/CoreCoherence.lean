import CoreMeaning
import TermUniqueness
import ClaimCompleteness

namespace SciCert.Scientific.Claims
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Predicates

theorem refArgument_injective {kind} {first second : TypedRef kind}
    (same : argumentValue (objectArgument first) = argumentValue (objectArgument second)) : first = second := by
  have raw : Graph.refValue first.raw = Graph.refValue second.raw := by
    simpa only [objectArgument,argumentValue,Value.object.injEq,List.cons.injEq,Prod.mk.injEq,and_true,true_and] using same
  exact typedRef_raw_injective (Graph.refValue_injective raw)

theorem alignedCandidate_unique {entries reference} (unique : Graph.UniqueEntries entries)
    {model : ModelView entries reference} (first second : AlignedCandidate model)
    (same : first.reference = second.reference) : first = second := by
  rcases first with ⟨fr,fv,fs⟩
  rcases second with ⟨sr,sv,ss⟩
  dsimp only at same
  subst sr
  have views := vectorView_unique unique fv sv
  subst sv
  rfl

/- A closed typed coordinate source is unique as an index, even though the
   wire admits both a bounded natural literal and a finite-index term. -/
theorem coordinateDenote_unique {Γ extent} (first second : CoordinateTerm Γ extent)
    (same : argumentValue (coordinateArgument first) = argumentValue (coordinateArgument second))
    (ρ : Env realModel Γ) : coordinateDenote ρ first = coordinateDenote ρ second := by
  cases first with
  | natural n hn nWire =>
    cases second with
    | natural m hm mWire =>
      have values : n = m := by simpa [coordinateArgument,argumentValue] using same
      subst m; rfl
    | finite term =>
      have input : term.input = .object [("tag",.string "nat"),("value",.integer (Int.ofNat n))] := by
        simpa [coordinateArgument,termArgument,argumentValue] using same.symm
      have wire : WireTerm term.input (.natural n) := by
        rw [input]
        exact .natural n nWire
      have typed := typedTerm_source_unique term.term (.natural n) term.source wire
      have impossible := congrArg Sigma.fst typed
      cases impossible
  | finite term =>
    cases second with
    | natural n hn nWire =>
      have input : term.input = .object [("tag",.string "nat"),("value",.integer (Int.ofNat n))] := by
        simpa [coordinateArgument,termArgument,argumentValue] using same
      have wire : WireTerm term.input (.natural n) := by
        rw [input]
        exact .natural n nWire
      have typed := typedTerm_source_unique term.term (.natural n) term.source wire
      have impossible := congrArg Sigma.fst typed
      cases impossible
    | finite other =>
      have inputs : term.input = other.input := by simpa [coordinateArgument,termArgument,argumentValue] using same
      have terms := checkedTerm_unique term other inputs
      subst other
      rfl

def coreSymbol {entries Γ input} : CoreAtom entries Γ input → Symbol
  | .matrixStable .. => .matrixStable
  | .vectorError .. => .vectorError
  | .qoiError .. => .qoiError
  | .pointwise .. => .pointwiseEnclosure
  | .expLower .. => .expLower
  | .meanCoverage .. => .meanCoverage
  | .physicalCoverage .. => .physicalMeanCoverage
  | .discrepancy .. => .meanDiscrepancy
  | .parameterNonempty .. => .parameterNonempty
  | .parameterInClass .. => .parameterInClass
  | .coverageMembership .. => .coverageMembership

def sourceSymbol : Json → Option Symbol
  | .object [("args",_), ("symbol",.string symbol),("tag",.string "predicate")] => decodeSymbol symbol
  | _ => none
theorem core_symbol_source {entries Γ input} (atom : CoreAtom entries Γ input) : sourceSymbol input = some (coreSymbol atom) := by
  cases atom <;> simp only [coreSymbol,atomInput,propositionValue,sourceSymbol,decodeSymbol_complete]

set_option maxHeartbeats 2000000 in
theorem coreMeaning_coherent {entries Γ firstInput secondInput} (unique : Graph.UniqueEntries entries)
    (world : World) (ρ : Env realModel Γ) (first : CoreAtom entries Γ firstInput)
    (second : CoreAtom entries Γ secondInput) (source : firstInput = secondInput) :
    coreMeaning unique world ρ first ↔ coreMeaning unique world ρ second := by
  have symbols : coreSymbol first = coreSymbol second := Option.some.inj
    ((core_symbol_source first).symm.trans ((congrArg sourceSymbol source).trans (core_symbol_source second)))
  cases first <;> cases second <;> simp only [coreSymbol] at symbols
  all_goals try contradiction
  all_goals simp only [atomInput,propositionValue,argumentValue,objectArgument,termArgument,
    List.map_cons,List.map_nil,Value.object.injEq,Value.array.injEq,List.cons.injEq,
    Prod.mk.injEq,true_and,and_true] at source
  case matrixStable.matrixStable fr fm ft sr sm st =>
    obtain ⟨refs,terms⟩ := source
    have rr := typedRef_raw_injective (Graph.refValue_injective refs)
    subst sr
    have mm := matrixView_unique unique fm sm
    subst sm
    have tt := checkedTerm_unique ft st terms
    subst st
    rfl
  case vectorError.vectorError fr fm fc fb fe sr sm sc sb se =>
    obtain ⟨refs,candidates,rhss,errors⟩ := source
    have rr := typedRef_raw_injective (Graph.refValue_injective refs)
    subst sr
    have mm := modelView_unique unique fm sm
    subst sm
    have cc := alignedCandidate_unique unique fc sc (typedRef_raw_injective (Graph.refValue_injective candidates))
    subst sc
    have bb := alignedCandidate_unique unique fb sb (typedRef_raw_injective (Graph.refValue_injective rhss))
    subst sb
    have ee := checkedTerm_unique fe se errors
    subst se
    rfl
  case qoiError.qoiError fr fm fc fb fj fe sr sm sc sb sj se =>
    obtain ⟨refs,candidates,rhss,coordinates,errors⟩ := source
    have rr := typedRef_raw_injective (Graph.refValue_injective refs)
    subst sr
    have mm := modelView_unique unique fm sm
    subst sm
    have cc := alignedCandidate_unique unique fc sc (typedRef_raw_injective (Graph.refValue_injective candidates))
    subst sc
    have bb := alignedCandidate_unique unique fb sb (typedRef_raw_injective (Graph.refValue_injective rhss))
    subst sb
    have ee := checkedTerm_unique fe se errors
    subst se
    have index := coordinateDenote_unique fj sj coordinates ρ
    simp only [coreMeaning,index]
  case pointwise.pointwise fr fm fc fe sr sm sc se =>
    obtain ⟨refs,candidates,errors⟩ := source
    have rr := typedRef_raw_injective (Graph.refValue_injective refs)
    subst sr
    rcases fm with ⟨fm,fs⟩
    rcases sm with ⟨sm,ss⟩
    have mm := modelView_unique unique fm sm
    subst sm
    have cc := alignedCandidate_unique unique fc sc (typedRef_raw_injective (Graph.refValue_injective candidates))
    subst sc
    have ee := checkedTerm_unique fe se errors
    subst se
    simp only [coreMeaning,modelCoefficient_witness_independent unique fm fs ss]
  case expLower.expLower fa fl sa sl =>
    obtain ⟨arguments,lowers⟩ := source
    have aa := checkedTerm_unique fa sa arguments
    subst sa
    have ll := checkedTerm_unique fl sl lowers
    subst sl
    rfl
  case meanCoverage.meanCoverage fr fp sr sp =>
    obtain ⟨_,refs⟩ := source
    have rr := typedRef_raw_injective (Graph.refValue_injective refs)
    subst sr
    rcases fp with ⟨fp,fs⟩
    rcases sp with ⟨sp,ss⟩
    have pp := procedureView_unique unique fp sp
    subst sp
    exact meanCoverage_witness_independent unique fp fs ss
  case physicalCoverage.physicalCoverage fr fp ftr ft fu fd sr sp str st su sd =>
    obtain ⟨refs,targets,discrepancies⟩ := source
    have rr := typedRef_raw_injective (Graph.refValue_injective refs)
    subst sr
    have tr := typedRef_raw_injective (Graph.refValue_injective targets)
    subst str
    rcases fp with ⟨fp,fs⟩
    rcases sp with ⟨sp,ss⟩
    have pp := procedureView_unique unique fp sp
    subst sp
    have tt := boundObject_unique unique ft st
    subst st
    have dd := checkedTerm_unique fd sd discrepancies
    subst sd
    simp only [coreMeaning,modelCoefficient_witness_independent unique fp.experiment.model fs ss]
  case discrepancy.discrepancy fr fm ftr ft fu fd sr sm str st su sd =>
    obtain ⟨refs,targets,discrepancies⟩ := source
    have rr := typedRef_raw_injective (Graph.refValue_injective refs)
    subst sr
    have tr := typedRef_raw_injective (Graph.refValue_injective targets)
    subst str
    rcases fm with ⟨fm,fs⟩
    rcases sm with ⟨sm,ss⟩
    have mm := modelView_unique unique fm sm
    subst sm
    have tt := boundObject_unique unique ft st
    subst st
    have dd := checkedTerm_unique fd sd discrepancies
    subst sd
    simp only [coreMeaning,modelCoefficient_witness_independent unique fm fs ss]
  case parameterNonempty.parameterNonempty => rfl
  case parameterInClass.parameterInClass fr fe ft sr se st =>
    obtain ⟨_,terms⟩ := source
    have tt := checkedTerm_unique ft st terms
    subst st
    rfl
  case coverageMembership.coverageMembership fr fp ft fv sr sp st sv =>
    obtain ⟨_,refs,parameters,observations⟩ := source
    have rr := typedRef_raw_injective (Graph.refValue_injective refs)
    subst sr
    rcases fp with ⟨fp,fs⟩
    rcases sp with ⟨sp,ss⟩
    have pp := procedureView_unique unique fp sp
    subst sp
    have tt := checkedTerm_unique ft st parameters
    subst st
    have vv := checkedTerm_unique fv sv observations
    subst sv
    simp only [coreMeaning,modelCoefficient_witness_independent unique fp.experiment.model fs ss]

#print axioms refArgument_injective
#print axioms alignedCandidate_unique
#print axioms coordinateDenote_unique
#print axioms core_symbol_source
#print axioms coreMeaning_coherent
end SciCert.Scientific.Claims
