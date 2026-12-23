import CommonProgram

namespace SciCert.Scientific.StatisticalProgram
open SciCert.Wire SciCert.Wire.Canonical

/- Preserve the immutable 0.3 source and proof reconstruction, rather than copy
   its decoder or change the meaning of any already-qualified certificate. -/
structure BaseInput where
  program : Shared.ProgramData
  request : Shared.Request
  deriving DecidableEq

def BaseInput.value (p : BaseInput) : Json := .object [("program",Shared.programValue p.program),("request",Shared.requestValue p.request)]
def extractBase : Json → Option BaseInput
  | .object [("program",program),("request",request)] => do some ⟨← Shared.decodeProgram 256 program,← Shared.decodeRequest 256 request⟩
  | _ => none
def decodeBase := Graph.checkedDecode extractBase BaseInput.value (fun _ => True)
theorem decodeBase_source {input base} (accepted : decodeBase input=some base) : input=base.value :=
  (Graph.checkedDecode_sound accepted).1

def limits : Limits := {bytes:=1000000,depth:=64,nodes:=200000,stringChars:=8192}
def BaseInput.bytes (p : BaseInput) : List UInt8 := (String.mk (renderFast (Shared.programValue p.program))).toUTF8.toList

def emptyBase : Shared.Context := ⟨none,[],by simp⟩
inductive BaseView : Option BaseInput → Option Roots.EnvironmentApproval → Type where
  | empty : BaseView none none
  | loaded {input approval} (root : Shared.OriginalProgram input.bytes limits input.request approval)
      (source : root.data=input.program) : BaseView (some input) approval

def BaseView.context {input approval} : BaseView input approval → Shared.Context
  | .empty => emptyBase
  | .loaded root _ => root.certificate.context

def BaseView.nodes {input approval} : (view : BaseView input approval) → List (Shared.BuiltNode view.context)
  | .empty => []
  | .loaded root _ => root.certificate.checked

def readBase (input : Option BaseInput) (approval : Option Roots.EnvironmentApproval) : Option (BaseView input approval) :=
  match input,approval with
  | none,none => some .empty
  | none,some _ => none
  | some input,approval => do
      let root ← Shared.certifyOriginalProgram input.bytes limits 256 input.request approval
      if source : root.data=input.program then some (.loaded root source) else none

theorem BaseView.node_source {input approval} (view : BaseView input approval) {node : Shared.BuiltNode view.context}
    (member : node∈view.nodes) : ∃ base,input=some base ∧ ∃ source∈base.program.nodes,
      source.reference=node.reference ∧ source.claim=node.claim := by
  cases view with
  | empty => simp [BaseView.nodes] at member
  | @loaded base approval root source =>
      have located : (node.reference,node.claim)∈root.certificate.checked.map (fun n => (n.reference,n.claim)) := List.mem_map.mpr ⟨node,member,rfl⟩
      rw [Shared.buildNodes_labels root.certificate.reconstruction] at located
      simp only [List.map_nil,List.nil_append] at located
      obtain ⟨data,original,equal⟩ := List.mem_map.mp located
      refine ⟨base,rfl,data,?_,(Prod.mk.inj equal).1,(Prod.mk.inj equal).2⟩
      simpa only [source] using original

#print axioms decodeBase_source
#print axioms BaseView.node_source
end SciCert.Scientific.StatisticalProgram
