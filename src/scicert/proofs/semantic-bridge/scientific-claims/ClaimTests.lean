import PropositionMeaning

namespace SciCert.Scientific.Claims
open SciCert.Wire SciCert.Scientific.Objects

theorem all_fifteen_symbols_roundtrip (s : Symbol) : decodeSymbol s.name = some s := by cases s <;> decide
theorem unknown_predicate_has_no_constructor : decodeSymbol "producer.trust-me/v1" = none := by decide
theorem joint_event_requires_at_least_one_event : ¬ SignatureValid .jointFailure [] := by decide
theorem bool_is_not_an_object_argument :
    ¬ SignatureValid .meanCoverage [.term (.bool true),.term (.bool false)] := by decide
theorem wrong_predicate_arity_rejects : ¬ SignatureValid .expLower [.term (.bool true)] := by decide
theorem extra_statement_field_rejects :
    (decodeStatement 8 (.object [("context",.array []),("extra",.bool true),("proposition",.object [("tag",.string "true")])])).isNone = true := by decide
theorem malformed_term_cannot_hide_in_false_antecedent :
    (readTerm 8 [] (.quantity dimensionless) (.term (.object [("index",.integer 1),("tag",.string "var")]))).isNone = true := by decide

def divisionByZero : Term [] (.quantity dimensionless) :=
  .div (.literal 1 dimensionless) (.literal 0 dimensionless) dimensionless (by decide)
theorem zero_division_has_no_all_environment_guard : ¬ Guards.GuardCertificate divisionByZero := by
  intro h
  have nonzero := (h (Guards.emptyEnv realModel)).2.2
  apply nonzero
  change ((0 : Rat) : ℝ) = 0
  norm_num
theorem source_guards_cannot_be_replaced_by_classical_truth :
    (False → (1 : ℝ)/0 = 0) ∧ ¬ Guards.GuardCertificate divisionByZero :=
  ⟨False.elim,zero_division_has_no_all_environment_guard⟩
theorem empty_logical_lists_have_distinct_meanings {entries Γ} (unique : Graph.UniqueEntries entries)
    (world : World) (ρ : Env realModel Γ) :
    conjunctionMeaning unique world .nil ρ ∧
    ¬ disjunctionMeaning unique world .nil ρ := ⟨True.intro,id⟩

#print axioms all_fifteen_symbols_roundtrip
#print axioms unknown_predicate_has_no_constructor
#print axioms joint_event_requires_at_least_one_event
#print axioms bool_is_not_an_object_argument
#print axioms wrong_predicate_arity_rejects
#print axioms extra_statement_field_rejects
#print axioms malformed_term_cannot_hide_in_false_antecedent
#print axioms zero_division_has_no_all_environment_guard
#print axioms source_guards_cannot_be_replaced_by_classical_truth
#print axioms empty_logical_lists_have_distinct_meanings
end SciCert.Scientific.Claims
