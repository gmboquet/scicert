import PropositionMeaning
import ContextCoherence

namespace SciCert.Scientific.Claims
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Predicates

inductive Form where
  | atom (symbol : Symbol)
  | truth | falsity | conjunction | disjunction | implication | universal | existential
  deriving DecidableEq

def sourceForm (input : Json) : Option Form :=
  match sourceSymbol input with
  | some symbol => some (.atom symbol)
  | none => match input with
    | .object [("tag",.string "true")] => some .truth
    | .object [("tag",.string "false")] => some .falsity
    | .object [("items",_), ("tag",.string "and")] => some .conjunction
    | .object [("items",_), ("tag",.string "or")] => some .disjunction
    | .object [("conclusion",_), ("premise",_), ("tag",.string "implies")] => some .implication
    | .object [("binder",_), ("body",_), ("tag",.string "forall")] => some .universal
    | .object [("binder",_), ("body",_), ("tag",.string "exists")] => some .existential
    | _ => none

def typedForm {entries Γ input} : TypedProposition entries Γ input → Form
  | .core atom => .atom (coreSymbol atom)
  | .truth => .truth
  | .falsity => .falsity
  | .conjunction .. => .conjunction
  | .disjunction .. => .disjunction
  | .implication .. => .implication
  | .universal .. => .universal
  | .existential .. => .existential
  | .falseAcceptance .. => .atom .falseAcceptance
  | .eventFailure .. => .atom .eventFailure
  | .eventInclusion .. => .atom .eventInclusion
  | .jointFailure .. => .atom .jointFailure

theorem typedForm_source {entries Γ input} (p : TypedProposition entries Γ input) :
    sourceForm input = some (typedForm p) := by
  cases p
  case core atom => unfold sourceForm; rw [core_symbol_source atom]; rfl
  all_goals simp [sourceForm,typedForm,sourceSymbol,logicalInput,quantifiedInput,
    atomInput,propositionValue,decodeSymbol_complete]

theorem same_source_same_form {entries Γ a b} (first : TypedProposition entries Γ a)
    (second : TypedProposition entries Γ b) (source : a = b) : typedForm first = typedForm second :=
  Option.some.inj ((typedForm_source first).symm.trans ((congrArg sourceForm source).trans (typedForm_source second)))

#print axioms typedForm_source
#print axioms same_source_same_form
end SciCert.Scientific.Claims
