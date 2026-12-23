import Mathlib.Data.Rat.Lemmas

/-! Denotation of the selected flat-spacetime pair and its two comparisons.
The exact source templates restrict this theorem to DF01's immutable originals. -/
namespace SciCert.Language.V1.RelativityClaim

structure Separation where
  time : ℚ
  space : ℚ

def selectedPair : Separation := ⟨1, 2⟩

def boost (event : Separation) : Separation :=
  ⟨(5 / 4) * (event.time - (3 / 5) * event.space),
   (5 / 4) * (event.space - (3 / 5) * event.time)⟩

def interval (event : Separation) : ℚ := event.space ^ 2 - event.time ^ 2

structure Statement where
  equalLeft : ℚ
  equalRight : ℚ
  lessLeft : ℚ
  lessRight : ℚ
  deriving DecidableEq

def Statement.Holds (statement : Statement) : Prop :=
  statement.equalLeft = statement.equalRight ∧ statement.lessLeft < statement.lessRight

def selectedStatement : Statement :=
  ⟨interval selectedPair, interval (boost selectedPair), (boost selectedPair).time, 0⟩

theorem selected_pair_sound : selectedStatement.Holds := by
  change interval selectedPair = interval (boost selectedPair) ∧ (boost selectedPair).time < 0
  decide +kernel

def sourceText : String :=
  "language \"1.0\";\n" ++
  "module dogfood.relativity version \"1.0\";\n" ++
  "\n" ++
  "import scicert.logic version \"1.0\" as logic;\n" ++
  "\n" ++
  "# c = 1. Coordinates use an explicit local record, not a global clock.\n" ++
  "record Separation { time: Rational; space: Rational; }\n" ++
  "fn boost(event: Separation) -> Separation {\n" ++
  "    return {time: (5 / 4) * (event.time - (3 / 5) * event.space),\n" ++
  "            space: (5 / 4) * (event.space - (3 / 5) * event.time)};\n" ++
  "}\n" ++
  "fn interval_value(event: Separation) -> Rational {\n" ++
  "    return event.space ^ 2 - event.time ^ 2;\n" ++
  "}\n" ++
  "let original: Separation = {time: 1, space: 2};\n" ++
  "let transformed = boost(original);\n" ++
  "let invariant_preserved = interval_value(original) == interval_value(transformed);\n" ++
  "let spacelike_order_changes = original.time > 0 and transformed.time < 0;\n" ++
  "input checked_evidence: Certificate;\n" ++
  "input assumptions: AssumptionSet;\n" ++
  "input assurance_plan: AssurancePlan;\n" ++
  "input protocol: ValidationProtocol;\n" ++
  "\n" ++
  "claim invariance {\n" ++
  "    kind = \"mathematical\";\n" ++
  "    subject = transformed;\n" ++
  "    statement = logic.and(\n" ++
  "        logic.equal(interval_value(original), interval_value(transformed)),\n" ++
  "        logic.less(transformed.time, 0)\n" ++
  "    );\n" ++
  "    assumptions = assumptions;\n" ++
  "    evidence = checked_evidence;\n" ++
  "}\n" ++
  "study relativity_check {\n" ++
  "    assurance = assurance_plan;\n" ++
  "    execute = [];\n" ++
  "    claims = [invariance];\n" ++
  "    use = protocol.intended_use;\n" ++
  "    report = \"relativity-invariant\";\n" ++
  "}\n"

def providerText : String :=
  "language \"1.0\";\n" ++
  "module scicert.logic version \"1.0\";\n" ++
  "\n" ++
  "# These values record exact statements. Evidence is checked separately.\n" ++
  "enum Relation { Equal; Less; }\n" ++
  "record Comparison { relation: Relation; left: Rational; right: Rational; }\n" ++
  "record Conjunction { left: Comparison; right: Comparison; }\n" ++
  "\n" ++
  "fn equal(left: Rational, right: Rational) -> Comparison {\n" ++
  "    return Comparison(Relation.Equal, left, right);\n" ++
  "}\n" ++
  "\n" ++
  "fn less(left: Rational, right: Rational) -> Comparison {\n" ++
  "    return Comparison(Relation.Less, left, right);\n" ++
  "}\n" ++
  "\n" ++
  "fn and(left: Comparison, right: Comparison) -> Conjunction {\n" ++
  "    return Conjunction(left, right);\n" ++
  "}\n"

structure Checked (source provider : List UInt8) (requested : Statement) : Prop where
  sourceMatches : sourceText.toUTF8.data.toList = source
  providerMatches : providerText.toUTF8.data.toList = provider
  statementMatches : selectedStatement = requested
  statementHolds : requested.Holds

#print axioms selected_pair_sound

end SciCert.Language.V1.RelativityClaim
