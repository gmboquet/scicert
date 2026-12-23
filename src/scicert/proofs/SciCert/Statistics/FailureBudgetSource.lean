import SciCert.Statistics.FailureBudget
import SciCert.Statistics.InputBridgeSource
namespace SciCert.Statistics.FailureBudgetSource
open SciCert.Wire SciCert.Wire.Fields
def claim? (bits : Nat) (value : Value) : Option FailureBudget.Claim := do
  let f ← object? ["format","bridge","law_risk","input_risk","execution_risk","total_risk"] value
  literal? "scicert-failure-budget-claim/0.1" (← field? f "format")
  some ⟨← InputBridgeSource.claim? bits (← field? f "bridge"),
    ← rational? bits (← field? f "law_risk"),← rational? bits (← field? f "input_risk"),
    ← rational? bits (← field? f "execution_risk"),← rational? bits (← field? f "total_risk")⟩
end SciCert.Statistics.FailureBudgetSource
