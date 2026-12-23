import GrammarAscii
import RenderingSize
import CanonicalRuntime

namespace SciCert.Wire.Canonical
open Grammar

theorem candidate_grammar {input : List Char} {value : Value} (h : Document input value) :
    ByteDocument (candidate value) (normalize value) := by
  have core := render_core (encodable_normalize (document_encodable h))
  have document : Document (render (normalize value)) (normalize value) := by
    simpa using Document.framed [] _ [] _ White.nil core White.nil
  exact document_toBytes document

theorem candidate_length {input : List Char} {value : Value} (h : Document input value) :
    (candidate value).length ≤ input.length := by
  simp only [candidate,List.length_map]
  exact Nat.le_trans (normalize_render_length value) (render_length_minimal h)

theorem candidate_admissible {input : List UInt8} {limits : Limits} {value : Value}
    (grammar : ByteDocument input value) (admissible : Admissible limits input value) :
    Admissible limits (candidate value) (normalize value) := by
  obtain ⟨pb,pd,pn,ps,byteBound,n,d,c,shape,nodes,depth,chars⟩ := admissible
  have smaller := candidate_length grammar.2
  simp only [List.length_map] at smaller
  exact ⟨pb,pd,pn,ps,Nat.le_trans smaller byteBound,n,d,c,normalize_shape shape,nodes,depth,chars⟩

theorem candidate_decodes {input : List UInt8} {limits : Limits} {value : Value}
    (grammar : ByteDocument input value) (admissible : Admissible limits input value) :
    parseBytes (candidate value) limits = .ok (normalize value) :=
  decoder_complete _ _ _ (candidate_grammar grammar.2) (candidate_admissible grammar admissible)

theorem canonicalEncode_of_document {input : List UInt8} {limits : Limits} {value : Value}
    (grammar : ByteDocument input value) (admissible : Admissible limits input value) :
    canonicalEncode value limits = .ok (candidate value) := by
  have parsed := candidate_decodes grammar admissible
  have equal : valueEq (normalize value) (normalize value) = true := (valueEq_iff _ _).mpr rfl
  simp only [canonicalEncode,parsed,equal]
  rfl

theorem canonicalEncode_complete {input : List UInt8} {limits : Limits} {value : Value}
    (h : parseBytes input limits = .ok value) : canonicalEncode value limits = .ok (candidate value) :=
  canonicalEncode_of_document (decoder_sound _ _ _ h).1 (decoder_sound _ _ _ h).2

theorem canonicalizeBytes_complete {input : List UInt8} {limits : Limits} {value : Value}
    (h : parseBytes input limits = .ok value) : canonicalizeBytes input limits = .ok (candidate value) := by
  unfold canonicalizeBytes
  rw [h]
  exact canonicalEncode_complete h

theorem canonicalizeBytes_iff {input output : List UInt8} {limits : Limits} :
    canonicalizeBytes input limits = .ok output ↔
      ∃ value, parseBytes input limits = .ok value ∧ output = candidate value := by
  constructor
  · intro h
    obtain ⟨value,parsed,encoded,outputParsed,same⟩ := canonicalizeBytes_sound h
    exact ⟨value,parsed,(canonicalEncode_sound encoded).1⟩
  · rintro ⟨value,parsed,rfl⟩
    exact canonicalizeBytes_complete parsed

theorem canonicalizeBytes_error_iff {input : List UInt8} {limits : Limits} {cause : EncodingError} :
    canonicalizeBytes input limits = .error cause ↔
      ∃ error, parseBytes input limits = .error error ∧ cause = .decoding error := by
  cases parsed : parseBytes input limits with
  | error error => simp [canonicalizeBytes,parsed,eq_comm]
  | ok value =>
    have complete := canonicalizeBytes_complete parsed
    simp only [complete,exists_false,reduceCtorEq,false_and]

theorem canonicalizeBytes_byte_bound {input output : List UInt8} {limits : Limits}
    (h : canonicalizeBytes input limits = .ok output) : output.length ≤ input.length := by
  obtain ⟨value,parsed,rfl⟩ := canonicalizeBytes_iff.mp h
  have bound := candidate_length (decoder_sound _ _ _ parsed).1.2
  simpa only [List.length_map] using bound

theorem canonicalizeBytesFast_complete {input : List UInt8} {limits : Limits} {value : Value}
    (h : parseBytes input limits = .ok value) : canonicalizeBytesFast input limits = .ok (candidate value) := by
  rw [canonicalizeBytesFast_eq]
  exact canonicalizeBytes_complete h

theorem accepted_candidate_meaning_iff {a b : Value} {inputA inputB : List UInt8} {la lb : Limits}
    (ha : parseBytes inputA la = .ok a) (hb : parseBytes inputB lb = .ok b) :
    candidate a = candidate b ↔ Same a b :=
  canonicalEncode_meaning_iff (accepted_wellKeyed ha) (accepted_wellKeyed hb)
    (canonicalEncode_complete ha) (canonicalEncode_complete hb)

theorem candidate_length_minimal {input : List UInt8} {a b : Value}
    (grammar : ByteDocument input b) (meaning : Same a b) : (candidate a).length ≤ input.length := by
  have same : candidate a = candidate b := by simp only [candidate,normalize_same meaning]
  rw [same]
  simpa only [List.length_map] using candidate_length grammar.2

theorem canonicalizeBytes_ne_mismatch (input : List UInt8) (limits : Limits) :
    canonicalizeBytes input limits ≠ .error .roundTripMismatch := by
  intro impossible
  obtain ⟨cause,parsed,same⟩ := canonicalizeBytes_error_iff.mp impossible
  cases same

#print axioms candidate_grammar
#print axioms candidate_length
#print axioms candidate_admissible
#print axioms candidate_decodes
#print axioms canonicalEncode_of_document
#print axioms canonicalEncode_complete
#print axioms canonicalizeBytes_complete
#print axioms canonicalizeBytes_iff
#print axioms canonicalizeBytes_error_iff
#print axioms canonicalizeBytes_byte_bound
#print axioms canonicalizeBytesFast_complete
#print axioms accepted_candidate_meaning_iff
#print axioms candidate_length_minimal
#print axioms canonicalizeBytes_ne_mismatch
end SciCert.Wire.Canonical
