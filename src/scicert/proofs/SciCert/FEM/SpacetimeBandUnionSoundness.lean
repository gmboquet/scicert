import SciCert.FEM.SpacetimeSurrogateSoundness

/-! The runtime union of closed bands merges intersecting intervals and
keeps the gaps between structural modes. -/
namespace SciCert.FEM.SpacetimeBandUnionSoundness

open SciCert.FEM.SpacetimeRemapUncertainty (Band bandLowerLE insertBand unionBands)
open SciCert.FEM.SpacetimeSurrogateSoundness (Encloses)

def EnclosesUnion (bands : List Band) (value : ℝ) : Prop :=
  ∃ band ∈ bands, Encloses band value

private theorem enclosesUnion_append (left right : List Band) (value : ℝ) :
    EnclosesUnion (left ++ right) value ↔ EnclosesUnion left value ∨ EnclosesUnion right value := by
  constructor
  · rintro ⟨band, member, within⟩
    exact (List.mem_append.mp member).imp (fun used => ⟨band, used, within⟩) (fun used => ⟨band, used, within⟩)
  · rintro (⟨band, used, within⟩ | ⟨band, used, within⟩)
    · exact ⟨band, List.mem_append.mpr (.inl used), within⟩
    · exact ⟨band, List.mem_append.mpr (.inr used), within⟩

private theorem enclosesUnion_cons (first : Band) (rest : List Band) (value : ℝ) :
    EnclosesUnion (first :: rest) value ↔ Encloses first value ∨ EnclosesUnion rest value := by
  constructor
  · rintro ⟨band, member, within⟩
    rcases List.mem_cons.mp member with rfl | used
    · exact .inl within
    · exact .inr ⟨band, used, within⟩
  · rintro (within | ⟨band, used, within⟩)
    · exact ⟨first, List.mem_cons_self, within⟩
    · exact ⟨band, List.mem_cons_of_mem _ used, within⟩

private theorem merge_encloses (first second : Band) (ordered : first.1 ≤ second.1)
    (touch : second.1 ≤ first.2) (value : ℝ) :
    Encloses (first.1, max first.2 second.2) value ↔ Encloses first value ∨ Encloses second value := by
  have starts : (first.1 : ℝ) ≤ (second.1 : ℝ) := by exact_mod_cast ordered
  have touches : (second.1 : ℝ) ≤ (first.2 : ℝ) := by exact_mod_cast touch
  simp only [Encloses, Rat.cast_max]
  constructor
  · rintro ⟨lower, upper⟩
    rcases le_max_iff.mp upper with firstUpper | secondUpper
    · exact .inl ⟨lower, firstUpper⟩
    · by_cases within : value ≤ (first.2 : ℝ)
      · exact .inl ⟨lower, within⟩
      · exact .inr ⟨touches.trans (le_of_not_ge within), secondUpper⟩
  · rintro (⟨lower, upper⟩ | ⟨lower, upper⟩)
    · exact ⟨lower, upper.trans (le_max_left _ _)⟩
    · exact ⟨starts.trans lower, upper.trans (le_max_right _ _)⟩

private theorem insertBand_encloses (prior : List Band) (next : Band) (value : ℝ)
    (ordered : ∀ band ∈ prior, band.1 ≤ next.1) :
    EnclosesUnion (insertBand prior next) value ↔ EnclosesUnion (next :: prior) value := by
  cases prior with
  | nil => rfl
  | cons current earlier =>
    by_cases touch : next.1 ≤ current.2
    · simp only [insertBand, if_pos touch, enclosesUnion_cons,
        merge_encloses current next (ordered current List.mem_cons_self) touch, or_assoc]
      rw [or_left_comm]
    · simp only [insertBand, if_neg touch]

private theorem insertBand_lower_bound (prior : List Band) (next : Band) (upper : ℚ)
    (earlier : ∀ band ∈ prior, band.1 ≤ upper) (upcoming : next.1 ≤ upper) :
    ∀ band ∈ insertBand prior next, band.1 ≤ upper := by
  cases prior with
  | nil =>
    intro band used
    have same : band = next := List.mem_singleton.mp used
    exact same.symm ▸ upcoming
  | cons current rest =>
    by_cases touch : next.1 ≤ current.2
    · intro band used
      simp only [insertBand, if_pos touch, List.mem_cons] at used
      rcases used with rfl | used
      · exact earlier current List.mem_cons_self
      · exact earlier band (List.mem_cons_of_mem _ used)
    · intro band used
      simp only [insertBand, if_neg touch, List.mem_cons] at used
      rcases used with rfl | same | used
      · exact upcoming
      · exact same.symm ▸ earlier current List.mem_cons_self
      · exact earlier band (List.mem_cons_of_mem _ used)

private theorem foldBands_encloses (upcoming prior : List Band) (value : ℝ)
    (ordered : upcoming.Pairwise fun a b => a.1 ≤ b.1)
    (earlier : ∀ band ∈ prior, ∀ next ∈ upcoming, band.1 ≤ next.1) :
    EnclosesUnion (upcoming.foldl insertBand prior) value ↔ EnclosesUnion (prior ++ upcoming) value := by
  induction upcoming generalizing prior with
  | nil => simp
  | cons next rest ih =>
    obtain ⟨headOrder, tailOrder⟩ := List.pairwise_cons.mp ordered
    have earlierNext : ∀ band ∈ prior, band.1 ≤ next.1 :=
      fun band member => earlier band member next List.mem_cons_self
    have remaining : ∀ band ∈ insertBand prior next, ∀ later ∈ rest, band.1 ≤ later.1 := by
      intro band member later laterUsed
      exact insertBand_lower_bound prior next later.1
        (fun old oldUsed => earlier old oldUsed later (List.mem_cons_of_mem _ laterUsed))
        (headOrder later laterUsed) band member
    rw [List.foldl_cons, ih _ tailOrder remaining]
    simp only [enclosesUnion_append, insertBand_encloses prior next value earlierNext,
      enclosesUnion_cons, or_assoc]
    rw [or_left_comm]

theorem unionBands_exact (bands : List Band) (value : ℝ) :
    EnclosesUnion (unionBands bands) value ↔ EnclosesUnion bands value := by
  let ordered := bands.mergeSort bandLowerLE
  have transitive (a b c : Band) (ab : bandLowerLE a b) (bc : bandLowerLE b c) : bandLowerLE a c := by
    simp only [bandLowerLE, decide_eq_true_eq] at ab bc ⊢
    exact ab.trans bc
  have total (a b : Band) : bandLowerLE a b || bandLowerLE b a := by
    apply Bool.or_eq_true_iff.mpr
    simpa only [bandLowerLE, decide_eq_true_eq] using le_total a.1 b.1
  have sorted : ordered.Pairwise fun a b => a.1 ≤ b.1 := by
    simpa only [bandLowerLE, decide_eq_true_eq] using List.sorted_mergeSort (le := bandLowerLE) transitive total bands
  have swept := foldBands_encloses ordered [] value sorted (by simp)
  have perm := List.mergeSort_perm bands bandLowerLE
  calc
    EnclosesUnion (unionBands bands) value ↔ EnclosesUnion (ordered.foldl insertBand []) value := by
      simp only [unionBands, List.stableSort_eq_mergeSort, EnclosesUnion, List.mem_reverse, ordered]
    _ ↔ EnclosesUnion ordered value := by simpa only [List.nil_append] using swept
    _ ↔ EnclosesUnion bands value := by
      unfold EnclosesUnion
      exact exists_congr (fun band => and_congr perm.mem_iff Iff.rfl)

#print axioms unionBands_exact

end SciCert.FEM.SpacetimeBandUnionSoundness
