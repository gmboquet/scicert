import CanonicalEncoding
namespace SciCert.Wire.Canonical

def testBytes (value : String) : List UInt8 := value.toList.map (fun c => UInt8.ofNat c.toNat)

theorem reordered_and_escaped_keys :
    canonicalizeBytes (testBytes " {\"z\":1, \"\\u0061\":2} ") =
      .ok (testBytes "{\"a\":2,\"z\":1}") := by rfl

theorem duplicate_escaped_key_rejected :
    canonicalizeBytes (testBytes "{\"a\":1,\"\\u0061\":2}") =
      .error (.decoding .duplicateKey) := by rfl

theorem slash_escape_is_removed :
    canonicalizeBytes (testBytes "\"a\\/b\"") = .ok (testBytes "\"a/b\"") := by rfl

theorem nested_sort_and_array_order :
    canonicalizeBytes (testBytes "[{\"z\":true,\"a\":false},2,1]") =
      .ok (testBytes "[{\"a\":false,\"z\":true},2,1]") := by rfl

theorem quote_and_backslash_are_escaped :
    quote "a\"\\b" = "\"a\\\"\\\\b\"".toList := by rfl

theorem signed_integer_extremes :
    canonicalizeBytes (testBytes "[-9223372036854775808,9223372036854775807]") =
      .ok (testBytes "[-9223372036854775808,9223372036854775807]") := by rfl

theorem out_of_range_integer_cannot_encode :
    canonicalEncode (.integer 9223372036854775808) = .error (.decoding .integerLimit) := by rfl

theorem non_ascii_value_cannot_encode :
    canonicalEncode (.string "é") = .error (.decoding .nonAscii) := by rfl

theorem duplicate_ast_cannot_encode :
    canonicalEncode (.object [("x",.integer 1),("x",.integer 2)]) =
      .error (.decoding .duplicateKey) := by rfl

theorem output_byte_limit_is_enforced :
    canonicalEncode (.array [.integer 1,.integer 2]) {bytes:=4} =
      .error (.decoding .byteLimit) := by rfl

theorem array_order_changes_meaning :
    ¬ Same (.array [.integer 1,.integer 2]) (.array [.integer 2,.integer 1]) := by
  intro h
  have falseEq := normalize_same h
  cases falseEq

theorem boolean_is_not_integer : ¬ Same (.bool true) (.integer 1) := by
  intro h
  have falseEq := normalize_same h
  cases falseEq

theorem changed_payload_changes_meaning :
    ¬ Same (.object [("a",.integer 1)]) (.object [("a",.integer 2)]) := by
  intro h
  have falseEq := normalize_same h
  simp [normalize,normalizeFields,sortFields,sortSteps] at falseEq

def constantHash (_ : List UInt8) : Nat := 0

theorem equal_hash_alone_does_not_imply_meaning :
    constantHash (testBytes "true") = constantHash (testBytes "1") ∧ ¬ Same (.bool true) (.integer 1) :=
  ⟨rfl,boolean_is_not_integer⟩

#print axioms reordered_and_escaped_keys
#print axioms duplicate_escaped_key_rejected
#print axioms slash_escape_is_removed
#print axioms nested_sort_and_array_order
#print axioms quote_and_backslash_are_escaped
#print axioms signed_integer_extremes
#print axioms out_of_range_integer_cannot_encode
#print axioms non_ascii_value_cannot_encode
#print axioms duplicate_ast_cannot_encode
#print axioms output_byte_limit_is_enforced
#print axioms array_order_changes_meaning
#print axioms boolean_is_not_integer
#print axioms changed_payload_changes_meaning
#print axioms equal_hash_alone_does_not_imply_meaning
end SciCert.Wire.Canonical
