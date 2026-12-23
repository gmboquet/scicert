import RenderingGrammar
namespace SciCert.Wire.Canonical
open Grammar

theorem fieldShapes_perm {a b : List (String × Value)} (p : a.Perm b)
    {n d c : Nat} (h : FieldShapes a n d c) : FieldShapes b n d c := by
  induction p generalizing n d c with
  | nil => exact h
  | cons field p ih =>
    cases h with
    | cons key value fields n d c ns ds cs head tail =>
      exact FieldShapes.cons key value _ n d c ns ds cs head (ih tail)
  | swap x y tail =>
    obtain ⟨kx,vx⟩ := x
    obtain ⟨ky,vy⟩ := y
    cases h with
    | cons key1 value1 fields n1 d1 c1 ns ds cs first rest =>
      cases rest with
      | cons key2 value2 fields n2 d2 c2 nr dr cr second rest =>
        have swapped := FieldShapes.cons kx vx ((ky,vy)::tail) n2 d2 c2 (n1+1+nr) (max d1 dr) (max ky.length (max c1 cr)) second
          (FieldShapes.cons ky vy tail n1 d1 c1 nr dr cr first rest)
        simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.max_assoc,Nat.max_comm,Nat.max_left_comm] using swapped
  | trans p q ih it => exact it (ih h)

theorem normalize_shape {value : Value} {n d c : Nat} (h : Shape value n d c) : Shape (normalize value) n d c := by
  apply Shape.recOn
    (motive_1:=fun v n d c _ => Shape (normalize v) n d c)
    (motive_2:=fun vs n d c _ => Shapes (normalizeValues vs) n d c)
    (motive_3:=fun fs n d c _ => FieldShapes (normalizeFields fs) n d c) h
  · exact Shape.null
  · intro b; exact Shape.bool b
  · intro n; exact Shape.integer n
  · intro s; exact Shape.string s
  · intro vs n d c shape ih; exact Shape.array _ n d c ih
  · intro fs n d c shape ih; exact Shape.object _ n d c (fieldShapes_perm (sortFields_perm _).symm ih)
  · exact Shapes.nil
  · intro value tail n d c ns ds cs head rest ih it; exact Shapes.cons _ _ n d c ns ds cs ih it
  · exact FieldShapes.nil
  · intro key value tail n d c ns ds cs head rest ih it; exact FieldShapes.cons key _ _ n d c ns ds cs ih it

#print axioms fieldShapes_perm
#print axioms normalize_shape
end SciCert.Wire.Canonical
