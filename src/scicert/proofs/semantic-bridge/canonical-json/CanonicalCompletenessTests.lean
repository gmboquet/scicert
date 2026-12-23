import CanonicalCompleteness
namespace SciCert.Wire.Canonical
open Grammar

theorem accepted_packet_always_has_canonical_output {bytes : List UInt8} {limits : Limits} {value : Value}
    (h : parseBytes bytes limits = .ok value) :
    ∃ output, canonicalizeBytesFast bytes limits = .ok output ∧ output.length ≤ bytes.length := by
  exact ⟨candidate value,canonicalizeBytesFast_complete h,
    canonicalizeBytes_byte_bound (canonicalizeBytes_complete h)⟩

theorem valid_input_has_no_new_logical_failure {bytes : List UInt8} {limits : Limits} {value : Value}
    (h : parseBytes bytes limits = .ok value) (cause : EncodingError) :
    canonicalizeBytes bytes limits ≠ .error cause := by
  rw [canonicalizeBytes_complete h]
  intro impossible
  cases impossible

theorem output_keeps_exact_structural_metrics {input : List UInt8} {limits : Limits} {value : Value}
    {n d c : Nat} (accepted : parseBytes input limits = .ok value) (shape : Shape value n d c) :
    parseBytes (candidate value) limits = .ok (normalize value) ∧ Shape (normalize value) n d c :=
  ⟨candidate_decodes (decoder_sound _ _ _ accepted).1 (decoder_sound _ _ _ accepted).2,normalize_shape shape⟩

theorem alias_length_cannot_exceed_original {source : List UInt8} {a b : Value}
    (grammar : ByteDocument source b) (same : Same a b) : (candidate a).length ≤ source.length :=
  candidate_length_minimal grammar same

def literalBytes (text : String) : List UInt8 := text.toList.map (fun c => UInt8.ofNat c.toNat)

theorem fully_escaped_string_at_exact_limits :
    canonicalizeBytesFast (literalBytes "\"\\u005c\\u0022\"") {bytes:=14,nodes:=1,stringChars:=2} =
      .ok (literalBytes "\"\\\\\\\"\"") := by rfl

theorem empty_container_nesting_is_preserved :
    canonicalizeBytesFast (literalBytes "[[]]") {bytes:=4,depth:=2,nodes:=2,stringChars:=1} =
      .ok (literalBytes "[[]]") := by rfl

theorem eighteen_digits_of_fuel_are_insufficient_for_int64_max :
    Nat.toDigitsCore 10 18 9223372036854775807 [] ≠ decimal 9223372036854775807 := by decide +kernel

theorem twenty_digit_fuel_reconstructs_int64_max :
    decimal 9223372036854775807 = "9223372036854775807".toList := by rfl

#print axioms accepted_packet_always_has_canonical_output
#print axioms valid_input_has_no_new_logical_failure
#print axioms output_keeps_exact_structural_metrics
#print axioms alias_length_cannot_exceed_original
#print axioms fully_escaped_string_at_exact_limits
#print axioms empty_container_nesting_is_preserved
#print axioms eighteen_digits_of_fuel_are_insufficient_for_int64_max
#print axioms twenty_digit_fuel_reconstructs_int64_max
end SciCert.Wire.Canonical
