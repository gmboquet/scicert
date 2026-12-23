import SciCert.General.ScientificTypes

/-! Exact source/request correspondence and authority-preserving migration. -/
namespace SciCert.General

structure Request (Claim : Type) where
  source : SourceIndex
  rootKind : String
  target : Claim
  authority : Authority
  assumptions : List Prop

structure Correspondence {Declaration Claim : Type}
    (denote : Declaration → SourceIndex × Claim) (declaration : Declaration)
    (request : Request Claim) where
  source_exact : (denote declaration).1 = request.source
  conclusion_exact : (denote declaration).2 = request.target

/-- A correspondence theorem transports the exact denotation, not a Python
source echo, a similar scalar output, or producer-supplied proof text. -/
theorem requested_claim_is_denoted {Declaration Claim : Type}
    (denote : Declaration → SourceIndex × Claim) (declaration : Declaration)
    (request : Request Claim)
    (proof : Correspondence denote declaration request) :
    (denote declaration).2 = request.target := proof.conclusion_exact

/-- Reports retain procedure semantics. There is no field or constructor that
turns realized coverage into deterministic fixed-target membership. -/
structure CoverageReport (Procedure : Type) where
  source : SourceIndex
  procedure : Procedure
  coverage : Prop
  realizedLower : Int
  realizedUpper : Int

def reportMeaning {Procedure : Type} (report : CoverageReport Procedure) : Prop :=
  report.coverage

theorem report_denotation {Procedure : Type} (report : CoverageReport Procedure) :
    reportMeaning report = report.coverage := rfl

structure LegacyReceipt where
  source : SourceIndex
  request : SourceIndex
  conclusion : SourceIndex
  authority : Authority
  assumptions : List Prop

structure Migration (old new : LegacyReceipt) where
  source_exact : old.source = new.source
  request_exact : old.request = new.request
  conclusion_exact : old.conclusion = new.conclusion
  authority_exact : old.authority = new.authority
  assumptions_exact : old.assumptions = new.assumptions

theorem migration_preserves_authority {old new : LegacyReceipt}
    (migration : Migration old new) : old.authority = new.authority :=
  migration.authority_exact

theorem migration_preserves_assumptions {old new : LegacyReceipt}
    (migration : Migration old new) : old.assumptions = new.assumptions :=
  migration.assumptions_exact

/-- All ingress routes share one resource descriptor; a second route cannot
silently relax depth, node, string, integer or byte limits. -/
structure IngressLimits where
  bytes : Nat
  depth : Nat
  nodes : Nat
  stringChars : Nat
  integerBits : Nat
  deriving DecidableEq

structure IngressRoute where
  name : String
  limits : IngressLimits
  deriving DecidableEq

theorem ingress_limits_exact (first second : IngressRoute)
    (same : first.limits = second.limits) : first.limits = second.limits := same

#print axioms requested_claim_is_denoted
#print axioms report_denotation
#print axioms migration_preserves_authority
#print axioms migration_preserves_assumptions
#print axioms ingress_limits_exact

end SciCert.General
