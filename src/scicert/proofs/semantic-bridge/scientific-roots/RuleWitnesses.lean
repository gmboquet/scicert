import ClaimObjects

namespace SciCert.Scientific.Roots
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims

def refsValue {kind} (refs : List (TypedRef kind)) : Json := .array (refs.map refJson)
def decodeRefs (kind : String) : Json → Option (List (TypedRef kind))
  | .array refs => refs.mapM (decodeTypedRef kind)
  | _ => none
theorem decodeRefs_complete {kind} (refs : List (TypedRef kind)) : decodeRefs kind (refsValue refs) = some refs := typedRefs_complete refs

/- Structural witness data only. A decoded witness is not a proof. -/
inductive RuleWitness where
  | assume (assumption : TypedRef "assumption")
  | cut (assumption : TypedRef "assumption") (replacement : TypedRef "certificate") (source : TypedRef "certificate")
  | stability (matrix : TypedRef "matrix") (stability_lower : RationalLiteral)
  | residual (candidate : TypedRef "vector") (model : TypedRef "model") (residual_upper : RationalLiteral) (rhs : TypedRef "vector") (stability : TypedRef "certificate")
  | coordinate (candidate : TypedRef "vector") (coordinate : Nat) (error_upper : RationalLiteral) (model : TypedRef "model") (solution_bound : TypedRef "certificate")
  | enclosure (candidate_coefficient : TypedRef "vector") (error_upper : RationalLiteral) (model : TypedRef "model") (qoi_bound : TypedRef "certificate")
  | exponential (argument : RationalLiteral) (degree : Nat) (lower : RationalLiteral)
  | mean (experiment : TypedRef "experiment") (pointwise_enclosure : TypedRef "certificate") (procedure : TypedRef "procedure") (tail : TypedRef "certificate")
  | coverageEvent (coverage : TypedRef "certificate") (event : TypedRef "event")
  | eventUnion (atoms : List (TypedRef "risk-atom"))
  | eventImplication (destination : TypedRef "event") (implication : TypedRef "certificate") (source : TypedRef "risk-atom")
  | physical (coverage : TypedRef "certificate") (discrepancy : TypedRef "assumption") (discrepancy_upper : RationalLiteral) (procedure : TypedRef "procedure")
  | falseAcceptance (coverage : TypedRef "certificate") (threshold : RationalLiteral)
  | nonempty (experiment : TypedRef "experiment") (parameter_witness : RationalLiteral)

def witnessRule : RuleWitness → String
  | .assume _ => "assume/v1"
  | .cut _ _ _ => "cut/v1"
  | .stability _ _ => "spd-gershgorin/v1"
  | .residual _ _ _ _ _ => "linear-residual/v1"
  | .coordinate _ _ _ _ _ => "coordinate-qoi/v1"
  | .enclosure _ _ _ _ => "bernoulli-enclosure/v1"
  | .exponential _ _ _ => "exp-lower/v1"
  | .mean _ _ _ _ => "bounded-mean/v1"
  | .coverageEvent _ _ => "coverage-event/v1"
  | .eventUnion _ => "event-union/v1"
  | .eventImplication _ _ _ => "event-implication/v1"
  | .physical _ _ _ _ => "physical-transport/v1"
  | .falseAcceptance _ _ => "false-accept/v1"
  | .nonempty _ _ => "nonempty-bernoulli/v1"

def witnessValue : RuleWitness → Json
  | .assume assumption => .object [("assumption",refJson assumption)]
  | .cut assumption replacement source => .object [("assumption",refJson assumption), ("replacement",refJson replacement), ("source",refJson source)]
  | .stability matrix stability_lower => .object [("matrix",refJson matrix), ("stability_lower",literalValue stability_lower)]
  | .residual candidate model residual_upper rhs stability => .object [("candidate",refJson candidate), ("model",refJson model), ("residual_upper",literalValue residual_upper), ("rhs",refJson rhs), ("stability",refJson stability)]
  | .coordinate candidate coordinate error_upper model solution_bound => .object [("candidate",refJson candidate), ("coordinate",unsignedValue coordinate), ("error_upper",literalValue error_upper), ("model",refJson model), ("solution_bound",refJson solution_bound)]
  | .enclosure candidate_coefficient error_upper model qoi_bound => .object [("candidate_coefficient",refJson candidate_coefficient), ("error_upper",literalValue error_upper), ("model",refJson model), ("qoi_bound",refJson qoi_bound)]
  | .exponential argument degree lower => .object [("argument",literalValue argument), ("degree",unsignedValue degree), ("lower",literalValue lower)]
  | .mean experiment pointwise_enclosure procedure tail => .object [("experiment",refJson experiment), ("pointwise_enclosure",refJson pointwise_enclosure), ("procedure",refJson procedure), ("tail",refJson tail)]
  | .coverageEvent coverage event => .object [("coverage",refJson coverage), ("event",refJson event)]
  | .eventUnion atoms => .object [("atoms",refsValue atoms)]
  | .eventImplication destination implication source => .object [("destination",refJson destination), ("implication",refJson implication), ("source",refJson source)]
  | .physical coverage discrepancy discrepancy_upper procedure => .object [("coverage",refJson coverage), ("discrepancy",refJson discrepancy), ("discrepancy_upper",literalValue discrepancy_upper), ("procedure",refJson procedure)]
  | .falseAcceptance coverage threshold => .object [("coverage",refJson coverage), ("relation",.string "le"), ("threshold",literalValue threshold)]
  | .nonempty experiment parameter_witness => .object [("experiment",refJson experiment), ("parameter_witness",literalValue parameter_witness)]

def WitnessValid : RuleWitness → Prop
  | .assume _ => True
  | .cut _ _ _ => True
  | .stability _ _ => True
  | .residual _ _ _ _ _ => True
  | .coordinate _ coordinate _ _ _ => coordinate ≤ 9223372036854775807
  | .enclosure _ _ _ _ => True
  | .exponential _ degree _ => degree ≤ 9223372036854775807
  | .mean _ _ _ _ => True
  | .coverageEvent _ _ => True
  | .eventUnion atoms => atoms ≠ []
  | .eventImplication _ _ _ => True
  | .physical _ _ _ _ => True
  | .falseAcceptance _ _ => True
  | .nonempty _ _ => True
instance (w : RuleWitness) : Decidable (WitnessValid w) := by cases w <;> unfold WitnessValid <;> infer_instance

def extractWitness : String → Json → Option RuleWitness
  | "assume/v1",.object [("assumption",assumption)] => do
    let assumption ← decodeTypedRef "assumption" assumption
    some (.assume assumption)
  | "cut/v1",.object [("assumption",assumption), ("replacement",replacement), ("source",source)] => do
    let assumption ← decodeTypedRef "assumption" assumption
    let replacement ← decodeTypedRef "certificate" replacement
    let source ← decodeTypedRef "certificate" source
    some (.cut assumption replacement source)
  | "spd-gershgorin/v1",.object [("matrix",matrix), ("stability_lower",stability_lower)] => do
    let matrix ← decodeTypedRef "matrix" matrix
    let stability_lower ← decodeLiteral stability_lower
    some (.stability matrix stability_lower)
  | "linear-residual/v1",.object [("candidate",candidate), ("model",model), ("residual_upper",residual_upper), ("rhs",rhs), ("stability",stability)] => do
    let candidate ← decodeTypedRef "vector" candidate
    let model ← decodeTypedRef "model" model
    let residual_upper ← decodeLiteral residual_upper
    let rhs ← decodeTypedRef "vector" rhs
    let stability ← decodeTypedRef "certificate" stability
    some (.residual candidate model residual_upper rhs stability)
  | "coordinate-qoi/v1",.object [("candidate",candidate), ("coordinate",coordinate), ("error_upper",error_upper), ("model",model), ("solution_bound",solution_bound)] => do
    let candidate ← decodeTypedRef "vector" candidate
    let coordinate ← decodeUnsigned coordinate
    let error_upper ← decodeLiteral error_upper
    let model ← decodeTypedRef "model" model
    let solution_bound ← decodeTypedRef "certificate" solution_bound
    some (.coordinate candidate coordinate error_upper model solution_bound)
  | "bernoulli-enclosure/v1",.object [("candidate_coefficient",candidate_coefficient), ("error_upper",error_upper), ("model",model), ("qoi_bound",qoi_bound)] => do
    let candidate_coefficient ← decodeTypedRef "vector" candidate_coefficient
    let error_upper ← decodeLiteral error_upper
    let model ← decodeTypedRef "model" model
    let qoi_bound ← decodeTypedRef "certificate" qoi_bound
    some (.enclosure candidate_coefficient error_upper model qoi_bound)
  | "exp-lower/v1",.object [("argument",argument), ("degree",degree), ("lower",lower)] => do
    let argument ← decodeLiteral argument
    let degree ← decodeUnsigned degree
    let lower ← decodeLiteral lower
    some (.exponential argument degree lower)
  | "bounded-mean/v1",.object [("experiment",experiment), ("pointwise_enclosure",pointwise_enclosure), ("procedure",procedure), ("tail",tail)] => do
    let experiment ← decodeTypedRef "experiment" experiment
    let pointwise_enclosure ← decodeTypedRef "certificate" pointwise_enclosure
    let procedure ← decodeTypedRef "procedure" procedure
    let tail ← decodeTypedRef "certificate" tail
    some (.mean experiment pointwise_enclosure procedure tail)
  | "coverage-event/v1",.object [("coverage",coverage), ("event",event)] => do
    let coverage ← decodeTypedRef "certificate" coverage
    let event ← decodeTypedRef "event" event
    some (.coverageEvent coverage event)
  | "event-union/v1",.object [("atoms",atoms)] => do
    let atoms ← decodeRefs "risk-atom" atoms
    some (.eventUnion atoms)
  | "event-implication/v1",.object [("destination",destination), ("implication",implication), ("source",source)] => do
    let destination ← decodeTypedRef "event" destination
    let implication ← decodeTypedRef "certificate" implication
    let source ← decodeTypedRef "risk-atom" source
    some (.eventImplication destination implication source)
  | "physical-transport/v1",.object [("coverage",coverage), ("discrepancy",discrepancy), ("discrepancy_upper",discrepancy_upper), ("procedure",procedure)] => do
    let coverage ← decodeTypedRef "certificate" coverage
    let discrepancy ← decodeTypedRef "assumption" discrepancy
    let discrepancy_upper ← decodeLiteral discrepancy_upper
    let procedure ← decodeTypedRef "procedure" procedure
    some (.physical coverage discrepancy discrepancy_upper procedure)
  | "false-accept/v1",.object [("coverage",coverage), ("relation",.string "le"), ("threshold",threshold)] => do
    let coverage ← decodeTypedRef "certificate" coverage
    let threshold ← decodeLiteral threshold
    some (.falseAcceptance coverage threshold)
  | "nonempty-bernoulli/v1",.object [("experiment",experiment), ("parameter_witness",parameter_witness)] => do
    let experiment ← decodeTypedRef "experiment" experiment
    let parameter_witness ← decodeLiteral parameter_witness
    some (.nonempty experiment parameter_witness)
  | _,_ => none

def decodeWitness (rule : String) := Graph.checkedDecode (extractWitness rule) witnessValue (fun w => WitnessValid w ∧ witnessRule w = rule)
theorem decodeWitness_source {rule input w} (h : decodeWitness rule input = some w) :
    input = witnessValue w ∧ WitnessValid w ∧ witnessRule w = rule := Graph.checkedDecode_sound h

theorem decodeWitness_complete (w : RuleWitness) (valid : WitnessValid w) : decodeWitness (witnessRule w) (witnessValue w) = some w := by
  apply Graph.checkedDecode_complete _ rfl ⟨valid,rfl⟩
  cases w with
  | assume assumption =>
    change ((decodeTypedRef "assumption" (refJson assumption)).bind _) = some (RuleWitness.assume assumption)
    rw [decodeTypedRef_complete]
    rfl
  | cut assumption replacement source =>
    change ((decodeTypedRef "assumption" (refJson assumption)).bind _) = some (RuleWitness.cut assumption replacement source)
    rw [decodeTypedRef_complete]
    change ((decodeTypedRef "certificate" (refJson replacement)).bind _) = some (RuleWitness.cut assumption replacement source)
    rw [decodeTypedRef_complete]
    change ((decodeTypedRef "certificate" (refJson source)).bind _) = some (RuleWitness.cut assumption replacement source)
    rw [decodeTypedRef_complete]
    rfl
  | stability matrix stability_lower =>
    change ((decodeTypedRef "matrix" (refJson matrix)).bind _) = some (RuleWitness.stability matrix stability_lower)
    rw [decodeTypedRef_complete]
    change ((decodeLiteral (literalValue stability_lower)).bind _) = some (RuleWitness.stability matrix stability_lower)
    rw [decodeLiteral_complete]
    rfl
  | residual candidate model residual_upper rhs stability =>
    change ((decodeTypedRef "vector" (refJson candidate)).bind _) = some (RuleWitness.residual candidate model residual_upper rhs stability)
    rw [decodeTypedRef_complete]
    change ((decodeTypedRef "model" (refJson model)).bind _) = some (RuleWitness.residual candidate model residual_upper rhs stability)
    rw [decodeTypedRef_complete]
    change ((decodeLiteral (literalValue residual_upper)).bind _) = some (RuleWitness.residual candidate model residual_upper rhs stability)
    rw [decodeLiteral_complete]
    change ((decodeTypedRef "vector" (refJson rhs)).bind _) = some (RuleWitness.residual candidate model residual_upper rhs stability)
    rw [decodeTypedRef_complete]
    change ((decodeTypedRef "certificate" (refJson stability)).bind _) = some (RuleWitness.residual candidate model residual_upper rhs stability)
    rw [decodeTypedRef_complete]
    rfl
  | coordinate candidate coordinate error_upper model solution_bound =>
    change ((decodeTypedRef "vector" (refJson candidate)).bind _) = some (RuleWitness.coordinate candidate coordinate error_upper model solution_bound)
    rw [decodeTypedRef_complete]
    change ((decodeUnsigned (unsignedValue coordinate)).bind _) = some (RuleWitness.coordinate candidate coordinate error_upper model solution_bound)
    rw [decodeUnsigned_complete coordinate valid]
    change ((decodeLiteral (literalValue error_upper)).bind _) = some (RuleWitness.coordinate candidate coordinate error_upper model solution_bound)
    rw [decodeLiteral_complete]
    change ((decodeTypedRef "model" (refJson model)).bind _) = some (RuleWitness.coordinate candidate coordinate error_upper model solution_bound)
    rw [decodeTypedRef_complete]
    change ((decodeTypedRef "certificate" (refJson solution_bound)).bind _) = some (RuleWitness.coordinate candidate coordinate error_upper model solution_bound)
    rw [decodeTypedRef_complete]
    rfl
  | enclosure candidate_coefficient error_upper model qoi_bound =>
    change ((decodeTypedRef "vector" (refJson candidate_coefficient)).bind _) = some (RuleWitness.enclosure candidate_coefficient error_upper model qoi_bound)
    rw [decodeTypedRef_complete]
    change ((decodeLiteral (literalValue error_upper)).bind _) = some (RuleWitness.enclosure candidate_coefficient error_upper model qoi_bound)
    rw [decodeLiteral_complete]
    change ((decodeTypedRef "model" (refJson model)).bind _) = some (RuleWitness.enclosure candidate_coefficient error_upper model qoi_bound)
    rw [decodeTypedRef_complete]
    change ((decodeTypedRef "certificate" (refJson qoi_bound)).bind _) = some (RuleWitness.enclosure candidate_coefficient error_upper model qoi_bound)
    rw [decodeTypedRef_complete]
    rfl
  | exponential argument degree lower =>
    change ((decodeLiteral (literalValue argument)).bind _) = some (RuleWitness.exponential argument degree lower)
    rw [decodeLiteral_complete]
    change ((decodeUnsigned (unsignedValue degree)).bind _) = some (RuleWitness.exponential argument degree lower)
    rw [decodeUnsigned_complete degree valid]
    change ((decodeLiteral (literalValue lower)).bind _) = some (RuleWitness.exponential argument degree lower)
    rw [decodeLiteral_complete]
    rfl
  | mean experiment pointwise_enclosure procedure tail =>
    change ((decodeTypedRef "experiment" (refJson experiment)).bind _) = some (RuleWitness.mean experiment pointwise_enclosure procedure tail)
    rw [decodeTypedRef_complete]
    change ((decodeTypedRef "certificate" (refJson pointwise_enclosure)).bind _) = some (RuleWitness.mean experiment pointwise_enclosure procedure tail)
    rw [decodeTypedRef_complete]
    change ((decodeTypedRef "procedure" (refJson procedure)).bind _) = some (RuleWitness.mean experiment pointwise_enclosure procedure tail)
    rw [decodeTypedRef_complete]
    change ((decodeTypedRef "certificate" (refJson tail)).bind _) = some (RuleWitness.mean experiment pointwise_enclosure procedure tail)
    rw [decodeTypedRef_complete]
    rfl
  | coverageEvent coverage event =>
    change ((decodeTypedRef "certificate" (refJson coverage)).bind _) = some (RuleWitness.coverageEvent coverage event)
    rw [decodeTypedRef_complete]
    change ((decodeTypedRef "event" (refJson event)).bind _) = some (RuleWitness.coverageEvent coverage event)
    rw [decodeTypedRef_complete]
    rfl
  | eventUnion atoms =>
    change ((decodeRefs "risk-atom" (refsValue atoms)).bind _) = some (RuleWitness.eventUnion atoms)
    rw [decodeRefs_complete]
    rfl
  | eventImplication destination implication source =>
    change ((decodeTypedRef "event" (refJson destination)).bind _) = some (RuleWitness.eventImplication destination implication source)
    rw [decodeTypedRef_complete]
    change ((decodeTypedRef "certificate" (refJson implication)).bind _) = some (RuleWitness.eventImplication destination implication source)
    rw [decodeTypedRef_complete]
    change ((decodeTypedRef "risk-atom" (refJson source)).bind _) = some (RuleWitness.eventImplication destination implication source)
    rw [decodeTypedRef_complete]
    rfl
  | physical coverage discrepancy discrepancy_upper procedure =>
    change ((decodeTypedRef "certificate" (refJson coverage)).bind _) = some (RuleWitness.physical coverage discrepancy discrepancy_upper procedure)
    rw [decodeTypedRef_complete]
    change ((decodeTypedRef "assumption" (refJson discrepancy)).bind _) = some (RuleWitness.physical coverage discrepancy discrepancy_upper procedure)
    rw [decodeTypedRef_complete]
    change ((decodeLiteral (literalValue discrepancy_upper)).bind _) = some (RuleWitness.physical coverage discrepancy discrepancy_upper procedure)
    rw [decodeLiteral_complete]
    change ((decodeTypedRef "procedure" (refJson procedure)).bind _) = some (RuleWitness.physical coverage discrepancy discrepancy_upper procedure)
    rw [decodeTypedRef_complete]
    rfl
  | falseAcceptance coverage threshold =>
    change ((decodeTypedRef "certificate" (refJson coverage)).bind _) = some (RuleWitness.falseAcceptance coverage threshold)
    rw [decodeTypedRef_complete]
    change ((decodeLiteral (literalValue threshold)).bind _) = some (RuleWitness.falseAcceptance coverage threshold)
    rw [decodeLiteral_complete]
    rfl
  | nonempty experiment parameter_witness =>
    change ((decodeTypedRef "experiment" (refJson experiment)).bind _) = some (RuleWitness.nonempty experiment parameter_witness)
    rw [decodeTypedRef_complete]
    change ((decodeLiteral (literalValue parameter_witness)).bind _) = some (RuleWitness.nonempty experiment parameter_witness)
    rw [decodeLiteral_complete]
    rfl

#print axioms decodeRefs_complete
#print axioms decodeWitness_source
#print axioms decodeWitness_complete
end SciCert.Scientific.Roots
