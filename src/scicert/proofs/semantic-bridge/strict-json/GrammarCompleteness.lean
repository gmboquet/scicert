import ContainerCompleteness

namespace SciCert.Wire.Grammar

theorem document_acceptance {input : List Char} {value : Value} (grammar : Document input value) :
    DocumentAcceptance input value := by
  apply Document.recOn
    (motive_1 := fun input value _ => DocumentAcceptance input value)
    (motive_2 := fun input value _ => CoreAcceptance input value)
    (motive_3 := fun input values _ => ArrayAcceptance input values)
    (motive_4 := fun input field _ => FieldRun input field)
    (motive_5 := fun input fields _ => MembersAcceptance input fields) grammar
  · intro left body right value l b r ih
    exact document_acceptance_framed l r ih
  · exact null_core_acceptance
  · exact true_core_acceptance
  · exact false_core_acceptance
  · intro input value token; exact integer_core_acceptance token
  · intro input value token; exact string_core_acceptance token
  · intro input values items ih; exact array_core_acceptance items ih
  · intro input fields items ih; exact object_core_acceptance items ih
  · intro input white; exact elements_empty_acceptance input
  · intro input value item ih; exact elements_one_acceptance ih
  · intro head tail value next values item remaining ihItem ihRemaining
    exact elements_more_acceptance ihItem ihRemaining
  · intro left key middle input name value l kt m vt ih
    exact field_run_framed l kt m ih
  · intro input white; exact members_empty_acceptance input
  · intro input field item ih; exact members_one_acceptance ih
  · intro head tail field next fields item remaining unique ihItem ihRemaining
    exact members_more_acceptance ihItem ihRemaining unique

theorem decoder_complete : DecoderComplete := by
  intro bytes limits value grammar admissible
  obtain ⟨ascii,document⟩ := grammar
  obtain ⟨positiveBytes,positiveDepth,positiveNodes,positiveStrings,byteBound,
    n,d,c,shape,nodeBound,depthBound,charBound⟩ := admissible
  have allAscii : bytes.all (fun b => b.toNat ≤ 127) = true := by simpa [List.all_eq_true] using ascii
  have notBOM : bytes.take 3 ≠ [239,187,191] := by
    intro same
    have member : (239 : UInt8) ∈ bytes.take 3 := by rw [same]; simp
    have found := ascii 239 (List.mem_of_mem_take member)
    change 239 ≤ 127 at found
    omega
  obtain ⟨remaining,parsed,ending⟩ := document_acceptance document limits n d c 0 limits.nodes
    (2*bytes.length+4) [] shape nodeBound (by omega) charBound
    (by simp only [List.length_map]; omega) True.intro
  simp only [List.append_nil] at parsed
  have empty : ws remaining = [] := by simpa [ws] using ending
  have validLimits : (limits.bytes == 0 || limits.depth == 0 || limits.nodes == 0 || limits.stringChars == 0) = false := by
    simp [show limits.bytes ≠ 0 by omega,show limits.depth ≠ 0 by omega,
      show limits.nodes ≠ 0 by omega,show limits.stringChars ≠ 0 by omega]
  unfold parseBytes
  simp only [validLimits,beq_iff_eq,if_false,show ¬ bytes.length > limits.bytes by omega,
    notBOM,allAscii,Bool.not_true,Bool.false_eq_true]
  rw [parsed]
  change (if (ws remaining).isEmpty then Except.ok value else .error Error.syntax) = .ok value
  simp [empty]

theorem document_has_shape {input : List Char} {value : Value} (grammar : Document input value) :
    ∃ n d c, Shape value n d c := by
  apply Document.recOn
    (motive_1 := fun _ value _ => ∃ n d c, Shape value n d c)
    (motive_2 := fun _ value _ => ∃ n d c, Shape value n d c)
    (motive_3 := fun _ values _ => ∃ n d c, Shapes values n d c)
    (motive_4 := fun _ field _ => ∃ n d c, FieldShapes [field] n d c)
    (motive_5 := fun _ fields _ => ∃ n d c, FieldShapes fields n d c) grammar
  · intro left body right value l b r ih; exact ih
  · exact ⟨1,0,0,Shape.null⟩
  · exact ⟨1,0,0,Shape.bool true⟩
  · exact ⟨1,0,0,Shape.bool false⟩
  · intro input value token; exact ⟨1,0,0,Shape.integer value⟩
  · intro input value token; exact ⟨1,0,value.length,Shape.string value⟩
  · intro input values items ih
    obtain ⟨n,d,c,shape⟩ := ih
    exact ⟨n+1,d+1,c,Shape.array values n d c shape⟩
  · intro input fields items ih
    obtain ⟨n,d,c,shape⟩ := ih
    exact ⟨n+1,d+1,c,Shape.object fields n d c shape⟩
  · intro input white; exact ⟨0,0,0,Shapes.nil⟩
  · intro input value item ih
    obtain ⟨n,d,c,shape⟩ := ih
    exact ⟨_,_,_,Shapes.cons value [] n d c 0 0 0 shape Shapes.nil⟩
  · intro head tail value next values item remaining ihItem ihRemaining
    obtain ⟨n,d,c,shape⟩ := ihItem
    obtain ⟨nr,dr,cr,tailShape⟩ := ihRemaining
    exact ⟨_,_,_,Shapes.cons value (next::values) n d c nr dr cr shape tailShape⟩
  · intro left key middle input name value l kt m vt ih
    obtain ⟨n,d,c,shape⟩ := ih
    exact ⟨_,_,_,FieldShapes.cons name value [] n d c 0 0 0 shape FieldShapes.nil⟩
  · intro input white; exact ⟨0,0,0,FieldShapes.nil⟩
  · intro input field item ih; exact ih
  · intro head tail field next fields item remaining unique ihItem ihRemaining
    obtain ⟨n,d,c,shape⟩ := ihItem
    obtain ⟨nr,dr,cr,tailShape⟩ := ihRemaining
    exact ⟨_,_,_,fieldShapes_append shape tailShape⟩

theorem document_value_deterministic {input : List Char} {first second : Value}
    (h1 : Document input first) (h2 : Document input second) : first = second := by
  obtain ⟨n1,d1,c1,s1⟩ := document_has_shape h1
  obtain ⟨n2,d2,c2,s2⟩ := document_has_shape h2
  let limits : Limits := {nodes:=n1+n2+1,depth:=d1+d2+1,stringChars:=c1+c2+1}
  obtain ⟨r1,p1,e1⟩ := document_acceptance h1 limits n1 d1 c1 0 limits.nodes (2*input.length+2) []
    s1 (by dsimp [limits]; omega) (by dsimp [limits]; omega) (by dsimp [limits]; omega) (by omega) True.intro
  obtain ⟨r2,p2,e2⟩ := document_acceptance h2 limits n2 d2 c2 0 limits.nodes (2*input.length+2) []
    s2 (by dsimp [limits]; omega) (by dsimp [limits]; omega) (by dsimp [limits]; omega) (by omega) True.intro
  rw [p1] at p2
  exact congrArg Parsed.value (Except.ok.inj p2)

theorem byte_document_value_deterministic {bytes : List UInt8} {first second : Value}
    (h1 : ByteDocument bytes first) (h2 : ByteDocument bytes second) : first = second :=
  document_value_deterministic h1.2 h2.2

theorem packet_fuel_adequate {bytes : List UInt8} {limits : Limits} {value : Value}
    (grammar : ByteDocument bytes value) (admissible : Admissible limits bytes value) :
    ∃ result, parseValue limits (2*bytes.length+4) 0 limits.nodes
      (bytes.map fun b => Char.ofNat b.toNat) = .ok result ∧ result.value = value ∧ ws result.rest = [] := by
  obtain ⟨pb,pd,pn,ps,byteBound,n,d,c,shape,nodeBound,depthBound,charBound⟩ := admissible
  obtain ⟨remaining,parsed,ending⟩ := document_acceptance grammar.2 limits n d c 0 limits.nodes
    (2*bytes.length+4) [] shape nodeBound (by omega) charBound
    (by simp only [List.length_map]; omega) True.intro
  exact ⟨⟨value,remaining,limits.nodes-n⟩,by simpa using parsed,rfl,by simpa [ws] using ending⟩

theorem decoder_iff {bytes : List UInt8} {limits : Limits} {value : Value} :
    parseBytes bytes limits = .ok value ↔ ByteDocument bytes value ∧ Admissible limits bytes value :=
  ⟨decoder_sound bytes limits value,fun h => decoder_complete bytes limits value h.1 h.2⟩

#print axioms document_acceptance
#print axioms decoder_complete
#print axioms document_has_shape
#print axioms document_value_deterministic
#print axioms byte_document_value_deterministic
#print axioms packet_fuel_adequate
#print axioms decoder_iff
#check document_acceptance
#check decoder_complete
#check packet_fuel_adequate
#check decoder_iff
#check document_value_deterministic
end SciCert.Wire.Grammar
