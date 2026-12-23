import SciCert.Wire.ResourceSoundness
import SciCert.Wire.RationalText
import Mathlib.Data.List.Perm.Basic

namespace SciCert.Wire.Fields
open SciCert.Wire

def object? (keys : List String) : Value → Option (List (String × Value))
  | .object fields => if List.Perm (fields.map Prod.fst) keys then some fields else none
  | _ => none

def field? (fields : List (String × Value)) (name : String) : Option Value := fields.lookup name

def literal? (expected : String) : Value → Option Unit
  | .string actual => if actual = expected then some () else none
  | _ => none

def natural? (maximum : Nat) : Value → Option Nat
  | .integer n => if 0 ≤ n ∧ n ≤ maximum then some n.toNat else none
  | _ => none

def rational? (bits : Nat) : Value → Option ℚ
  | .string text => NumericText.rational? bits text
  | _ => none

def array? {α : Type} (decode : Value → Option α) : Value → Option (List α)
  | .array entries => entries.mapM decode
  | _ => none

theorem mapM_member_input {α β : Type} {decode : α → Option β} {inputs : List α} {outputs : List β}
    (accepted : inputs.mapM decode = some outputs) {output : β} (used : output ∈ outputs) :
    ∃ input ∈ inputs, decode input = some output := by
  induction inputs generalizing outputs with
  | nil =>
    have same : [] = outputs := Option.some.inj accepted
    rw [← same] at used
    cases used
  | cons first rest ih =>
    rw [List.mapM_cons] at accepted
    obtain ⟨decoded, head, continued⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨remaining, tail, finished⟩ := Option.bind_eq_some_iff.mp continued
    rw [← Option.some.inj finished, List.mem_cons] at used
    rcases used with rfl | later
    · exact ⟨first, List.mem_cons_self, head⟩
    · obtain ⟨input, member, decodedInput⟩ := ih tail later
      exact ⟨input, List.mem_cons_of_mem _ member, decodedInput⟩

theorem array_member_of_accept {α : Type} {decode : Value → Option α} {value : Value}
    {output : List α} (accepted : array? decode value = some output) {row : α} (used : row ∈ output) :
    ∃ entries, value = .array entries ∧ ∃ entry ∈ entries, decode entry = some row := by
  cases value <;> simp only [array?] at accepted
  all_goals try contradiction
  exact ⟨_, rfl, mapM_member_input accepted used⟩

theorem rational_has_text_meaning {bits value q} (accepted : rational? bits value = some q) :
    ∃ text, value = .string text ∧ NumericText.RationalText bits text q := by
  cases value <;> simp only [rational?] at accepted
  all_goals try contradiction
  exact ⟨_, rfl, (NumericText.rational_iff_independent_text _ _ _).mp accepted⟩

def decodeBytes {α : Type} (decode : Value → Option α) (bytes : List UInt8)
    (limits : Limits) : Option α := do
  match parseBytes bytes limits with
  | .error _ => none
  | .ok value => decode value

theorem decodeBytes_sound {α : Type} {decode : Value → Option α}
    {bytes limits result} (accepted : decodeBytes decode bytes limits = some result) :
    ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      decode value = some result := by
  unfold decodeBytes at accepted
  cases parsing : parseBytes bytes limits with
  | error error => simp [parsing] at accepted
  | ok value =>
    simp only [parsing] at accepted
    exact ⟨value, (Grammar.decoder_sound _ _ _ parsing).1,
      (Grammar.decoder_sound _ _ _ parsing).2, accepted⟩

#print axioms rational_has_text_meaning
#print axioms array_member_of_accept
#print axioms decodeBytes_sound
end SciCert.Wire.Fields
