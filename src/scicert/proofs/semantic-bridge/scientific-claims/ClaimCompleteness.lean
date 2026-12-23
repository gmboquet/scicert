import ClaimSyntax

namespace SciCert.Scientific.Claims
open SciCert.Wire SciCert.Scientific.Objects

theorem decodeSymbol_complete (s : Symbol) : decodeSymbol s.name = some s := by cases s <;> decide
theorem decodeArgument_complete (a : Argument) (valid : ArgumentValid a) : decodeArgument (argumentValue a) = some a := by
  apply Graph.checkedDecode_complete _ rfl valid
  cases a with
  | object r =>
    change (Argument.object <$> Graph.decodeRef (Graph.refValue r)) = some (.object r)
    rw [Graph.decodeRef_complete r valid]
    rfl
  | term input => rfl

private theorem mapM_encoded {α β} (encode : α → β) (decode : β → Option α) (xs : List α)
    (complete : ∀ x ∈ xs,decode (encode x) = some x) : (xs.map encode).mapM decode = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := complete x (by simp)
    have tail := ih (fun x hx => complete x (by simp [hx]))
    simp only [List.map_cons,List.mapM_cons,head,tail]
    rfl

def RawProposition.height : RawProposition → Nat
  | .truth | .falsity | .atom _ _ => 0
  | .conjunction items | .disjunction items =>
    (items.attach.map (fun p => p.val.height)).foldr max 0 + 1
  | .implication a b => max a.height b.height + 1
  | .universal _ body | .existential _ body => body.height + 1
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem p.property; omega)

private theorem member_le_maximum {xs : List Nat} {n : Nat} (member : n ∈ xs) : n ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at member
  | cons x xs ih =>
    rcases List.mem_cons.mp member with rfl | rest
    · exact Nat.le_max_left _ _
    · exact (ih rest).trans (Nat.le_max_right _ _)

private theorem child_height {items : List RawProposition} {p : RawProposition} (member : p ∈ items) :
    p.height ≤ (items.attach.map (fun p => p.val.height)).foldr max 0 :=
  member_le_maximum (List.mem_map.mpr ⟨⟨p,member⟩,List.mem_attach _ _,rfl⟩)

theorem extractProposition_complete (p : RawProposition) (valid : rawValid p = true) (fuel : Nat)
    (enough : p.height < fuel) : extractProposition fuel (propositionValue p) = some p := by
  induction fuel generalizing p with
  | zero => omega
  | succ fuel ih =>
    cases p with
    | truth | falsity => simp only [propositionValue,extractProposition]
    | atom symbol args =>
      have allowed : SignatureValid symbol args := of_decide_eq_true (by simpa only [rawValid] using valid)
      have decoded := mapM_encoded argumentValue decodeArgument args
        (fun arg member => decodeArgument_complete arg (allowed.2.2.2 arg member))
      simp [propositionValue,extractProposition,decodeSymbol_complete,decoded,allowed]
    | conjunction items | disjunction items =>
      have allValid : items.attach.all (fun p => rawValid p.val) = true :=
        (Bool.and_eq_true_iff.mp (by simpa only [rawValid] using valid)).2
      have children : ∀ p ∈ items,extractProposition fuel (propositionValue p) = some p := by
        intro p member
        have good : rawValid p = true := (List.all_eq_true.mp allValid) ⟨p,member⟩ (List.mem_attach _ _)
        have bound := child_height member
        apply ih p good
        simp only [RawProposition.height] at enough
        omega
      have decoded := mapM_encoded propositionValue (extractProposition fuel) items children
      simp only [propositionValue,extractProposition,decoded]
      rfl
    | implication a b =>
      obtain ⟨va,vb⟩ := Bool.and_eq_true_iff.mp (by simpa only [rawValid] using valid)
      simp only [RawProposition.height] at enough
      have da := ih a va (by omega)
      have db := ih b vb (by omega)
      simp only [propositionValue,extractProposition,da,db]
      rfl
    | universal binder body | existential binder body =>
      obtain ⟨vb,vbody⟩ := Bool.and_eq_true_iff.mp (by simpa only [rawValid] using valid)
      have allowed : BinderValid binder := of_decide_eq_true vb
      have db := decodeBinder_complete binder allowed
      have dbody := ih body vbody (by simp only [RawProposition.height] at enough; omega)
      simp only [propositionValue,extractProposition,db,dbody]
      rfl

theorem decodeProposition_complete (p : RawProposition) (valid : rawValid p = true) (fuel : Nat)
    (enough : p.height < fuel) : decodeProposition fuel (propositionValue p) = some p :=
  Graph.checkedDecode_complete (extractProposition_complete p valid fuel enough) rfl valid

#print axioms decodeSymbol_complete
#print axioms decodeArgument_complete
#print axioms extractProposition_complete
#print axioms decodeProposition_complete
end SciCert.Scientific.Claims
