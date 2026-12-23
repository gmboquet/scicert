import SciCert.Statistics.SequentialFamily
import SciCert.Statistics.SequentialPredictable
import SciCert.General.AffineFamilySource

namespace SciCert.Statistics.SequentialSource
open SciCert.Wire SciCert.Wire.Fields

def claim? (bits : Nat) (value : Value) : Option Sequential.Claim := do
  let f ← object? ["format","output_type","variance","intercept","slope","numerical_error","risk"] value
  literal? "scicert-sequential-claim/0.1" (← field? f "format")
  some ⟨← SciCert.Scientific.MeasureSource.type? (← field? f "output_type"),
    ← rational? (min bits 256) (← field? f "variance"),
    ← rational? (min bits 256) (← field? f "intercept"),
    ← rational? (min bits 256) (← field? f "slope"),
    ← rational? (min bits 256) (← field? f "numerical_error"),
    ← rational? (min bits 256) (← field? f "risk")⟩

def predictableClaim? (bits : Nat) (value : Value) : Option SequentialPredictable.Claim := do
  let f ← object? ["format","output_type","initial_variance","variance_decay","multiplier","numerical_error","risk"] value
  literal? "scicert-sequential-predictable-claim/0.1" (← field? f "format")
  some ⟨← SciCert.Scientific.MeasureSource.type? (← field? f "output_type"),
    ← rational? (min bits 256) (← field? f "initial_variance"),
    ← rational? (min bits 256) (← field? f "variance_decay"),
    ← rational? (min bits 256) (← field? f "multiplier"),
    ← rational? (min bits 256) (← field? f "numerical_error"),
    ← rational? (min bits 256) (← field? f "risk")⟩

def witness? (bits : Nat) (value : Value) : Option Sequential.Witness := do
  let f ← object? ["prefactor","decay","prefactor_degree","decay_degree"] value
  some ⟨← rational? (min bits 256) (← field? f "prefactor"),
    ← rational? (min bits 256) (← field? f "decay"),
    ← natural? 32 (← field? f "prefactor_degree"),← natural? 32 (← field? f "decay_degree")⟩

def family? (bits : Nat) (value : Value) : Option SequentialFamily.Claim := do
  let f ← object? ["format","family","procedure"] value
  literal? "scicert-sequential-family-claim/0.1" (← field? f "format")
  some ⟨← SciCert.General.AffineFamilySource.claim? bits (← field? f "family"),
    ← claim? bits (← field? f "procedure")⟩
end SciCert.Statistics.SequentialSource
