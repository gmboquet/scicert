import SciCert.FEM.SpacetimeBernsteinSoundness
import SciCert.FEM.SpacetimeSurrogateSource

/-! One interpretation of the original named monomials for both enclosure
branches, followed by the signed donor projection and discrepancy law. -/
namespace SciCert.FEM.SpacetimeSurrogateSoundness

noncomputable section

open scoped BigOperators
open SciCert.FEM.SpacetimeRemapUncertainty (Band DonorResponse)
open SciCert.FEM.SpacetimeSurrogate
open SciCert.FEM.SpacetimeBernsteinSoundness
  (OriginalInside bounds_nonlinear_range evaluatePolynomial evaluatePrepared prepareTensor_labels)

def powersValue (point : String → ℝ) (powers : Powers) : ℝ :=
  ∏ name ∈ (powers.map Prod.fst).toFinset, (point name) ^ (powers.lookup name).getD 0

def termValue (point : String → ℝ) (term : Powers × ℚ) : ℝ :=
  (term.2 : ℝ) * powersValue point term.1

def polynomialValue (point : String → ℝ) (form : Polynomial) : ℝ :=
  (form.map (termValue point)).sum

def Encloses (band : Band) (value : ℝ) : Prop :=
  (band.1 : ℝ) ≤ value ∧ value ≤ (band.2 : ℝ)

private theorem tensorNames_nodup (form : Polynomial) : (tensorNames form).Nodup := by
  unfold tensorNames
  rw [List.stableSort_eq_mergeSort]
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _)

private theorem termName_in_tensorNames {form : Polynomial} {term : Powers × ℚ} (member : term ∈ form)
    {name : String} (used : name ∈ term.1.map Prod.fst) : name ∈ tensorNames form := by
  unfold tensorNames
  rw [List.stableSort_eq_mergeSort]
  apply (List.mergeSort_perm _ _).mem_iff.mpr
  apply List.mem_dedup.mpr
  exact List.mem_flatMap.mpr ⟨term, member, used⟩

private theorem lookup_absent (powers : Powers) (name : String) (absent : name ∉ powers.map Prod.fst) :
    powers.lookup name = none := by
  apply List.lookup_eq_none_iff.mpr
  intro row member
  have different : name ≠ row.1 := fun same => absent (List.mem_map.mpr ⟨row, member, same.symm⟩)
  simp [different]

private theorem powersValue_on_axes (point : String → ℝ) (powers : Powers) (axes : List String)
    (distinct : axes.Nodup) (covers : ∀ name ∈ powers.map Prod.fst, name ∈ axes) :
    (axes.map (fun name => (point name) ^ (powers.lookup name).getD 0)).prod = powersValue point powers := by
  rw [← List.prod_toFinset _ distinct]
  unfold powersValue
  symm
  apply Finset.prod_subset
  · intro name member
    exact List.mem_toFinset.mpr (covers name (List.mem_toFinset.mp member))
  · intro name _ extra
    have missing := lookup_absent powers name (fun found => extra (List.mem_toFinset.mpr found))
    simp [missing]

/-- The dense coordinate product retains exactly the original sparse powers.
Unused physical coordinates contribute a factor of one. -/
theorem evaluatePrepared_named (input : PreparedTensor) (form : Polynomial) (point : String → ℝ)
    (terms : input.terms.toList = form) (labels : input.axes.toList.map Prod.fst = tensorNames form) :
    evaluatePrepared input point = polynomialValue point form := by
  unfold evaluatePrepared evaluatePolynomial
  have rowProduct (term : Fin input.terms.size) :
      (∏ axis : Fin input.axes.size, (point input.axes[axis.val].1) ^ input.power term axis) =
        powersValue point input.terms[term.val].1 := by
    let factor := fun name => (point name) ^ (input.terms[term.val].1.lookup name).getD 0
    have ordered :
        (List.ofFn (fun axis : Fin input.axes.size => factor input.axes[axis.val].1)) =
          ((input.axes.toList.map Prod.fst).map factor) := by
      rw [List.map_map]
      simpa only [Array.length_toList, Array.getElem_toList, Function.comp_def] using
        (List.ofFn_getElem_eq_map input.axes.toList (fun axis => factor axis.1))
    have member : input.terms[term.val] ∈ form := by
      rw [← terms]
      exact Array.getElem_mem_toList term.isLt
    rw [← List.prod_ofFn]
    change (List.ofFn (fun axis : Fin input.axes.size => factor input.axes[axis.val].1)).prod = _
    rw [ordered, labels]
    exact powersValue_on_axes point input.terms[term.val].1 (tensorNames form)
      (tensorNames_nodup form) (fun _ used => termName_in_tensorNames member used)
  calc
    _ = ∑ term : Fin input.terms.size, termValue point input.terms[term.val] := by
      apply Finset.sum_congr rfl
      intro term _
      simp only [rowProduct, termValue, PreparedTensor.coefficient]
    _ = polynomialValue point form := by
      unfold polynomialValue
      rw [← terms, ← List.sum_ofFn]
      congr 1
      simpa only [Array.length_toList, Array.getElem_toList] using
        (List.ofFn_getElem_eq_map input.terms.toList (termValue point))

private theorem affineTerm_range (box : ParameterBox) (point : String → ℝ) (inside : OriginalInside box point)
    (term : Powers × ℚ) {range : Band} (accepted : affineTermBounds? box term = some range) :
    Encloses range (termValue point term) := by
  rcases term with ⟨powers, amount⟩
  cases powers with
  | nil =>
    have result : (amount, amount) = range := Option.some.inj accepted
    rw [← result]
    simp [Encloses, termValue, powersValue]
  | cons key rest =>
    rcases key with ⟨name, exponent⟩
    cases rest with
    | cons other remaining =>
      rcases exponent with _ | _ | _ <;> simp [affineTermBounds?] at accepted
    | nil =>
      rcases exponent with _ | _ | exponent
      · simp [affineTermBounds?] at accepted
      · rw [affineTermBounds?] at accepted
        obtain ⟨band, source, issued⟩ := Option.bind_eq_some_iff.mp accepted
        obtain ⟨lo, hi⟩ := band
        have result : (min (amount * lo) (amount * hi), max (amount * lo) (amount * hi)) = range :=
          Option.some.inj issued
        have ordered := inside name (lo, hi) source
        rw [← result]
        have evaluated : termValue point ([(name, 1)], amount) = (amount : ℝ) * point name := by
          simp [termValue, powersValue]
        rw [evaluated]
        let low := amount * lo
        let high := amount * hi
        let projected := (amount : ℝ) * point name
        change (↑(min low high) : ℝ) ≤ projected ∧ projected ≤ (↑(max low high) : ℝ)
        by_cases sign : 0 ≤ (amount : ℝ)
        · have lower : (low : ℝ) ≤ projected := by
            simpa [low, projected] using mul_le_mul_of_nonneg_left ordered.1 sign
          have upper : projected ≤ (high : ℝ) := by
            simpa [high, projected] using mul_le_mul_of_nonneg_left ordered.2 sign
          exact ⟨(Rat.cast_le.mpr (min_le_left low high)).trans lower,
            upper.trans (Rat.cast_le.mpr (le_max_right low high))⟩
        · have nonpositive := le_of_lt (lt_of_not_ge sign)
          have lower : (high : ℝ) ≤ projected := by
            simpa [high, projected] using mul_le_mul_of_nonpos_left ordered.2 nonpositive
          have upper : projected ≤ (low : ℝ) := by
            simpa [low, projected] using mul_le_mul_of_nonpos_left ordered.1 nonpositive
          exact ⟨(Rat.cast_le.mpr (min_le_right low high)).trans lower,
            upper.trans (Rat.cast_le.mpr (le_max_left low high))⟩
      · simp [affineTermBounds?] at accepted

private theorem affineTerms_range (box : ParameterBox) (point : String → ℝ) (inside : OriginalInside box point)
    (form : Polynomial) {bands : List Band} (completed : form.mapM (affineTermBounds? box) = some bands) :
    Encloses ((bands.map Prod.fst).sum, (bands.map Prod.snd).sum) (polynomialValue point form) := by
  induction form generalizing bands with
  | nil =>
    have empty : bands = [] := by simpa using completed.symm
    simp [Encloses, polynomialValue, empty]
  | cons term rest ih =>
    rw [List.mapM_cons] at completed
    obtain ⟨first, firstAccepted, next⟩ := Option.bind_eq_some_iff.mp completed
    obtain ⟨others, moreAccepted, issued⟩ := Option.bind_eq_some_iff.mp next
    have exactBands : first :: others = bands := Option.some.inj issued
    rw [← exactBands]
    have head := affineTerm_range box point inside term firstAccepted
    have tail := ih moreAccepted
    change (first.1 : ℝ) ≤ termValue point term ∧ _ at head
    change (↑((others.map Prod.fst).sum) : ℝ) ≤ polynomialValue point rest ∧ _ at tail
    exact ⟨by simpa only [polynomialValue, List.map_cons, List.sum_cons, Rat.cast_add] using
      add_le_add head.1 tail.1,
      by simpa only [polynomialValue, List.map_cons, List.sum_cons, Rat.cast_add] using add_le_add head.2 tail.2⟩

theorem affineBounds_range (box : ParameterBox) (form : Polynomial) (point : String → ℝ)
    (inside : OriginalInside box point) {result : Band} (accepted : affineBounds? box form = some result) :
    Encloses result (polynomialValue point form) := by
  unfold affineBounds? at accepted
  obtain ⟨bands, computed, finished⟩ := Option.bind_eq_some_iff.mp accepted
  have same : ((bands.map Prod.fst).sum, (bands.map Prod.snd).sum) = result := Option.some.inj finished
  rw [← same]
  exact affineTerms_range box point inside form computed

private theorem nonzeroTerms_value (point : String → ℝ) (form : Polynomial) :
    polynomialValue point (nonzeroTerms form) = polynomialValue point form := by
  induction form with
  | nil => rfl
  | cons term rest ih =>
    by_cases zero : term.2 = 0
    · simpa [nonzeroTerms, polynomialValue, termValue, zero] using ih
    · simpa [nonzeroTerms, polynomialValue, zero] using congrArg (termValue point term + ·) ih

/-- Both actual evaluator branches enclose the same sparse real polynomial
on the original closed physical parameter box. -/
theorem bounds_range (box : ParameterBox) (form : Polynomial) (depth : Nat) (point : String → ℝ)
    (inside : OriginalInside box point) {result : Band} (accepted : bounds? box form depth = some result) :
    Encloses result (polynomialValue point form) := by
  rw [← nonzeroTerms_value point form]
  cases branch : affineForm (nonzeroTerms form) with
  | true =>
    have computed : affineBounds? box (nonzeroTerms form) = some result := by
      simpa [bounds?, branch] using accepted
    exact affineBounds_range box (nonzeroTerms form) point inside computed
  | false =>
    obtain ⟨input, built, terms, lower, upper⟩ := bounds_nonlinear_range box form depth point branch inside accepted
    have value := evaluatePrepared_named input (nonzeroTerms form) point terms
      (prepareTensor_labels box (nonzeroTerms form) input built)
    rw [← value]
    exact ⟨lower, upper⟩

private theorem addTerm_value (point : String → ℝ) (powers : Powers) (amount : ℚ) (target : Polynomial) :
    polynomialValue point (addTerm powers amount target) =
      polynomialValue point target + (amount : ℝ) * powersValue point powers := by
  induction target with
  | nil => simp [addTerm, polynomialValue, termValue]
  | cons term rest ih =>
    rcases term with ⟨key, prior⟩
    by_cases same : powers = key
    · subst key
      simp [addTerm, polynomialValue, termValue] <;> ring
    · rw [addTerm, if_neg same]
      change termValue point (key, prior) + polynomialValue point (addTerm powers amount rest) =
        (termValue point (key, prior) + polynomialValue point rest) + (amount : ℝ) * powersValue point powers
      rw [ih]
      ring

theorem addScaled_value (point : String → ℝ) (target input : Polynomial) (scale : ℚ) :
    polynomialValue point (addScaled target input scale) =
      polynomialValue point target + (scale : ℝ) * polynomialValue point input := by
  induction input generalizing target with
  | nil => simp [addScaled, polynomialValue]
  | cons term rest ih =>
    rcases term with ⟨powers, amount⟩
    change polynomialValue point (addScaled (addTerm powers (scale * amount) target) rest scale) = _
    rw [ih, addTerm_value]
    simp only [polynomialValue, termValue, List.map_cons, List.sum_cons, Rat.cast_mul]
    ring

private def weightedFormsValue (point : String → ℝ) (terms : List (Polynomial × ℚ)) : ℝ :=
  (terms.map (fun row => (row.2 : ℝ) * polynomialValue point row.1)).sum

private theorem foldProjection_value (point : String → ℝ) (terms : List (Polynomial × ℚ))
    (initial : Polynomial) :
    polynomialValue point (terms.foldl (fun result row => addScaled result row.1 row.2) initial) =
      polynomialValue point initial + weightedFormsValue point terms := by
  induction terms generalizing initial with
  | nil => simp [weightedFormsValue]
  | cons row rest ih =>
    change polynomialValue point (rest.foldl (fun result row => addScaled result row.1 row.2)
      (addScaled initial row.1 row.2)) = _
    rw [ih, addScaled_value]
    simp only [weightedFormsValue, List.map_cons, List.sum_cons]
    ring

def donorProjectionValue (point : String → ℝ) (models : DonorModels) (donors : List DonorResponse) : ℝ :=
  (donors.map (fun donor => (donor.mean : ℝ) *
    polynomialValue point ((models.lookup donor.name).getD []))).sum

private theorem donorProjectionInput_value (point : String → ℝ) (models : DonorModels)
    (donors : List DonorResponse) {terms : List (Polynomial × ℚ)}
    (computed : donors.mapM (donorProjectionInput? models) = some terms) :
    weightedFormsValue point terms = donorProjectionValue point models donors := by
  induction donors generalizing terms with
  | nil =>
    have empty : terms = [] := by simpa using computed.symm
    simp [empty, weightedFormsValue, donorProjectionValue]
  | cons donor rest ih =>
    rw [List.mapM_cons] at computed
    obtain ⟨head, found, tail⟩ := Option.bind_eq_some_iff.mp computed
    obtain ⟨remaining, read, issued⟩ := Option.bind_eq_some_iff.mp tail
    have rows : head :: remaining = terms := Option.some.inj issued
    unfold donorProjectionInput? at found
    obtain ⟨model, fromOriginal, selected⟩ := Option.bind_eq_some_iff.mp found
    have first : (model, donor.mean) = head := Option.some.inj selected
    rw [← rows, ← first]
    have restValue := ih read
    simp only [weightedFormsValue, donorProjectionValue, List.map_cons, List.sum_cons, fromOriginal,
      Option.getD_some] at restValue ⊢
    rw [restValue]

/-- The selected donor sensitivities weight the original model values over a
single shared real parameter point. -/
theorem project_value (point : String → ℝ) (models : DonorModels) (donors : List DonorResponse)
    {form : Polynomial} (projected : project? models donors = some form) :
    polynomialValue point form = donorProjectionValue point models donors := by
  unfold project? at projected
  obtain ⟨terms, read, issued⟩ := Option.bind_eq_some_iff.mp projected
  have same : terms.foldl (fun result row => addScaled result row.1 row.2) [] = form := Option.some.inj issued
  rw [← same, foldProjection_value, donorProjectionInput_value point models donors read] <;> simp [polynomialValue]

/-- The three native ranges enclose the original projected reference,
surrogate and their signed difference simultaneously at each physical point. -/
theorem enclose_range (pair : ModelPair) (donors : List DonorResponse) (point : String → ℝ)
    (inside : OriginalInside pair.box point) {ranges : Enclosure} (accepted : enclose? pair donors = some ranges) :
    Encloses ranges.reference (donorProjectionValue point pair.reference donors) ∧
    Encloses ranges.surrogate (donorProjectionValue point pair.surrogate donors) ∧
    Encloses ranges.discrepancy
      (donorProjectionValue point pair.reference donors - donorProjectionValue point pair.surrogate donors) := by
  unfold enclose? at accepted
  obtain ⟨reference, projectedReference, rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨surrogate, projectedSurrogate, boxes⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨r, boundedReference, remaining⟩ := Option.bind_eq_some_iff.mp boxes
  obtain ⟨s, boundedSurrogate, discrepancy⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨d, boundedDiscrepancy, issued⟩ := Option.bind_eq_some_iff.mp discrepancy
  have qualified : Enclosure.mk r s d = ranges := Option.some.inj issued
  have refValue := project_value point pair.reference donors projectedReference
  have surValue := project_value point pair.surrogate donors projectedSurrogate
  have signedValue : polynomialValue point (addScaled reference surrogate (-1)) =
      donorProjectionValue point pair.reference donors - donorProjectionValue point pair.surrogate donors := by
    rw [addScaled_value, refValue, surValue]
    norm_num <;> ring
  rw [← qualified, ← signedValue, ← refValue, ← surValue]
  exact ⟨bounds_range pair.box reference _ point inside boundedReference,
    bounds_range pair.box surrogate _ point inside boundedSurrogate,
    bounds_range pair.box (addScaled reference surrogate (-1)) _ point inside boundedDiscrepancy⟩

theorem encloses_absolute (band : Band) (value : ℝ) (inside : Encloses band value) :
    |value| ≤ (↑(max (abs band.1) (abs band.2)) : ℝ) := by
  let magnitude := max (abs band.1) (abs band.2)
  have low : (↑(-magnitude) : ℝ) ≤ (band.1 : ℝ) :=
    Rat.cast_le.mpr ((neg_le_neg (le_max_left (abs band.1) (abs band.2))).trans (neg_abs_le band.1))
  have high : (band.2 : ℝ) ≤ (magnitude : ℝ) :=
    Rat.cast_le.mpr ((le_abs_self band.2).trans (le_max_right (abs band.1) (abs band.2)))
  have lower := low.trans inside.1
  rw [Rat.cast_neg] at lower
  exact abs_le.mpr ⟨lower, inside.2.trans high⟩

/-- Success of the native witness comparison binds all three reported ranges
and the discrepancy magnitude to the same real parameter point. -/
theorem checkedAssessment_range (bits : Nat) (pair : ModelPair) (donors : List DonorResponse)
    (report : SciCert.Wire.Value) (point : String → ℝ) (inside : OriginalInside pair.box point)
    {ranges : Enclosure}
    (accepted : SciCert.FEM.SpacetimeSurrogateSource.checkAssessmentRanges? bits pair donors report = some ranges) :
    Encloses ranges.reference (donorProjectionValue point pair.reference donors) ∧
    Encloses ranges.surrogate (donorProjectionValue point pair.surrogate donors) ∧
    Encloses ranges.discrepancy
      (donorProjectionValue point pair.reference donors - donorProjectionValue point pair.surrogate donors) ∧
    |donorProjectionValue point pair.reference donors - donorProjectionValue point pair.surrogate donors| ≤
      (↑(max (abs ranges.discrepancy.1) (abs ranges.discrepancy.2)) : ℝ) := by
  have computed :=
    SciCert.FEM.SpacetimeSurrogateSource.checkedAssessment_computed bits pair donors report accepted
  obtain ⟨reference, surrogate, difference⟩ := enclose_range pair donors point inside computed
  exact ⟨reference, surrogate, difference, encloses_absolute ranges.discrepancy _ difference⟩

#print axioms evaluatePrepared_named
#print axioms bounds_range
#print axioms project_value
#print axioms enclose_range
#print axioms checkedAssessment_range

end
end SciCert.FEM.SpacetimeSurrogateSoundness
