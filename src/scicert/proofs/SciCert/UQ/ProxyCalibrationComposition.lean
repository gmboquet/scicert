import SciCert.UQ.ProxyCalibration

/-! A rational certificate for composing two registered polygonal transfer
curves. Each output segment has an original first-stage segment and one
second-stage segment covering its entire intermediate image. The checked
identity includes both ends of every segment. -/
namespace SciCert.UQ.ProxyCalibrationComposition

open ProxyCalibration (Band Segment inside)

def graph (segments : List Segment) (x y : ℝ) : Prop :=
  ∃ s ∈ segments, inside (s.x0,s.x1) x ∧ s.value x = y

private def chainFrom (s : Segment) : List Segment → Bool
  | [] => decide (s.x0 < s.x1)
  | t :: rest => decide (s.x0 < s.x1 ∧ s.x1 = t.x0 ∧ s.y1 = t.y0) && chainFrom t rest

private def chain : List Segment → Bool
  | [] => false
  | s :: rest => chainFrom s rest

private def lastX (s : Segment) : List Segment → ℚ
  | [] => s.x1
  | t :: rest => lastX t rest

def support? : List Segment → Option Band
  | [] => none
  | s :: rest => some (s.x0, lastX s rest)

private def valueQ (s : Segment) (x : ℚ) : ℚ := s.y0 + s.slope * (x - s.x0)

private def follows (f a b : Segment) : Bool :=
  let lo := valueQ a f.x0
  let hi := valueQ a f.x1
  decide (b.x0 ≤ lo ∧ lo ≤ b.x1 ∧ b.x0 ≤ hi ∧ hi ≤ b.x1 ∧
    f.y0 = valueQ b lo ∧ f.slope = b.slope * a.slope)

private def witnessed (first second : List Segment) (f : Segment) : Bool :=
  first.any fun a => decide (a.x0 ≤ f.x0 ∧ f.x1 ≤ a.x1) && second.any (follows f a)

/-- Exact rational admission of a continuous composed graph on the full
first-stage support, with no extrapolation beyond either original chart. -/
def checked (first second flat : List Segment) : Bool :=
  chain first && (chain second && (chain flat && (decide (support? first = support? flat) &&
    flat.all (witnessed first second))))

private theorem head_valid {s : Segment} {rest : List Segment} (ok : chainFrom s rest = true) :
    s.x0 < s.x1 := by
  cases rest with
  | nil => exact of_decide_eq_true ok
  | cons t ts => exact (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1

private theorem chain_bounds (a : Segment) (tail : List Segment) (ok : chainFrom a tail = true)
    (s : Segment) (used : s ∈ a :: tail) : a.x0 ≤ s.x0 ∧ s.x1 ≤ lastX a tail := by
  induction tail generalizing a s with
  | nil =>
    obtain rfl := List.mem_singleton.mp used
    exact ⟨le_rfl,le_rfl⟩
  | cons b rest ih =>
    obtain ⟨step,later⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨strict,knot,_⟩ := of_decide_eq_true step
    rcases List.mem_cons.mp used with rfl | used
    · have endBound := ih b later b (by simp)
      exact ⟨le_rfl, by rw [knot]; exact (head_valid later).le.trans endBound.2⟩
    · obtain ⟨lo,hi⟩ := ih b later s used
      exact ⟨strict.le.trans (by simpa only [knot] using lo),hi⟩

private theorem cover_from (a : Segment) (rest : List Segment) (ok : chainFrom a rest = true)
    (x : ℝ) (hx : inside (a.x0,lastX a rest) x) :
    ∃ s ∈ a :: rest, inside (s.x0,s.x1) x := by
  induction rest generalizing a with
  | nil => exact ⟨a,by simp,hx⟩
  | cons b tail ih =>
    obtain ⟨step,later⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,knot,_⟩ := of_decide_eq_true step
    by_cases ends : x ≤ (a.x1 : ℝ)
    · exact ⟨a,by simp,hx.1,ends⟩
    · obtain ⟨s,member,position⟩ := ih b later ⟨by rw [← knot]; exact le_of_not_ge ends,hx.2⟩
      exact ⟨s,List.mem_cons_of_mem _ member,position⟩

private theorem point_unique (a : Segment) (tail : List Segment) (ok : chainFrom a tail = true)
    (x : ℝ) (s t : Segment) (hs : s ∈ a :: tail) (ht : t ∈ a :: tail)
    (sx : inside (s.x0,s.x1) x) (tx : inside (t.x0,t.x1) x) : s.value x = t.value x := by
  induction tail generalizing a s t with
  | nil =>
    obtain rfl := List.mem_singleton.mp hs
    obtain rfl := List.mem_singleton.mp ht
    rfl
  | cons b rest ih =>
    obtain ⟨step,later⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨strict,knot,reading⟩ := of_decide_eq_true step
    have cross (q : Segment) (member : q ∈ b :: rest)
        (ax : inside (a.x0,a.x1) x) (qx : inside (q.x0,q.x1) x) : a.value x = q.value x := by
      have starts : (b.x0 : ℝ) ≤ q.x0 := by exact_mod_cast (chain_bounds b rest later q member).1
      have atKnot : x = (b.x0 : ℝ) :=
        le_antisymm (by simpa only [knot] using ax.2) (starts.trans qx.1)
      have bx : inside (b.x0,b.x1) x := by
        rw [atKnot]
        exact ⟨le_rfl,by exact_mod_cast (head_valid later).le⟩
      have adjacent := ProxyCalibration.adjacent_values_agree a b strict knot reading
      have eq := ih b later b q (by simp) member bx qx
      rw [knot, ← atKnot] at adjacent
      exact adjacent.trans eq
    rcases List.mem_cons.mp hs with hsHead | hsRest
    · rcases List.mem_cons.mp ht with htHead | htRest
      · rw [hsHead, htHead]
      · rw [hsHead] at sx ⊢
        exact cross t htRest sx tx
    · rcases List.mem_cons.mp ht with htHead | htRest
      · rw [htHead] at tx ⊢
        exact (cross s hsRest tx sx).symm
      · exact ih b later s t hsRest htRest sx tx

private theorem graph_unique {ss : List Segment} (ordered : chain ss = true) {x y z : ℝ}
    (one : graph ss x y) (two : graph ss x z) : y = z := by
  obtain ⟨s,hs,sx,rfl⟩ := one
  obtain ⟨t,ht,tx,rfl⟩ := two
  cases ss with
  | nil => simp at hs
  | cons a rest => exact point_unique a rest ordered x s t hs ht sx tx

private theorem cast_valueQ (s : Segment) (x : ℚ) : (valueQ s x : ℝ) = s.value x := by
  simp [valueQ,Segment.value]

private theorem image_inside (a : Segment) (b : Band) (lo hi x : ℝ)
    (start : inside b (a.value lo)) (finish : inside b (a.value hi)) (lx : lo ≤ x) (xh : x ≤ hi) :
    inside b (a.value x) := by
  by_cases sign : 0 ≤ (a.slope : ℝ)
  · have inc : Monotone a.value := fun _ _ h =>
      add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) sign) _
    exact ⟨start.1.trans (inc lx),(inc xh).trans finish.2⟩
  · have dec : Antitone a.value := fun _ _ h =>
      add_le_add_left (mul_le_mul_of_nonpos_left (sub_le_sub_right h _) (le_of_not_ge sign)) _
    exact ⟨finish.1.trans (dec xh),(dec lx).trans start.2⟩

private theorem global_stages {first second : List Segment} {f : Segment}
    (ok : witnessed first second f = true) (x : ℝ) (fx : inside (f.x0,f.x1) x) :
    ∃ z, graph first x z ∧ graph second z (f.value x) := by
  obtain ⟨a,ha,both⟩ := List.any_eq_true.mp ok
  obtain ⟨contained,secondUsed⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨starts,ends⟩ := of_decide_eq_true contained
  obtain ⟨b,hb,composition⟩ := List.any_eq_true.mp secondUsed
  obtain ⟨ll,lu,hl,hu,base,slope⟩ := of_decide_eq_true composition
  have start : inside (b.x0,b.x1) (a.value f.x0) := by
    rw [← cast_valueQ]
    exact ⟨by exact_mod_cast ll,by exact_mod_cast lu⟩
  have finish : inside (b.x0,b.x1) (a.value f.x1) := by
    rw [← cast_valueQ]
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩
  have offsetEq : (f.y0 : ℝ) = b.value (a.value f.x0) := by
    simpa only [cast_valueQ] using congrArg (fun t : ℚ => (t : ℝ)) base
  have slopeEq : (f.slope : ℝ) = (b.slope : ℝ) * (a.slope : ℝ) := by exact_mod_cast slope
  refine ⟨a.value x, ⟨a,ha,⟨(by exact_mod_cast starts : (a.x0 : ℝ) ≤ f.x0).trans fx.1,
    fx.2.trans (by exact_mod_cast ends)⟩,rfl⟩, b,hb,
    image_inside a _ _ _ x start finish fx.1 fx.2,?_⟩
  simp only [Segment.value] at offsetEq ⊢
  rw [offsetEq,slopeEq]
  ring

private theorem common_cover {first flat : List Segment} (fst : chain first = true)
    (composed : chain flat = true) (same : support? first = support? flat)
    {x z : ℝ} (original : graph first x z) : ∃ s ∈ flat, inside (s.x0,s.x1) x := by
  obtain ⟨q,member,pos,_⟩ := original
  cases first with
  | nil => simp at member
  | cons a tail =>
    cases flat with
    | nil => simp [chain] at composed
    | cons b rest =>
      have endpoints : (a.x0,lastX a tail) = (b.x0,lastX b rest) := Option.some.inj same
      obtain ⟨lo,hi⟩ := chain_bounds a tail fst q member
      apply cover_from b rest composed x
      rw [← endpoints]
      exact ⟨(by exact_mod_cast lo : (a.x0 : ℝ) ≤ q.x0).trans pos.1,pos.2.trans (by exact_mod_cast hi)⟩

/-- The flattened registration denotes exactly the relational composition,
including shared endpoints, flat first stages and folds in either stage. -/
theorem checked_graph_iff {first second flat : List Segment} (h : checked first second flat = true)
    (x y : ℝ) : graph flat x y ↔ ∃ z : ℝ, graph first x z ∧ graph second z y := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨fst,snd,composed,same,pieces⟩ := h
  constructor
  · rintro ⟨f,hf,fx,rfl⟩
    exact global_stages (pieces f hf) x fx
  · rintro ⟨z,atFirst,atSecond⟩
    obtain ⟨f,hf,fx⟩ := common_cover fst composed same atFirst
    obtain ⟨v,firstValue,secondValue⟩ := global_stages (pieces f hf) x fx
    have zv : v = z := graph_unique fst firstValue atFirst
    exact ⟨f,hf,fx,graph_unique snd (zv ▸ secondValue) atSecond⟩

private def restriction (f a : Segment) : Bool :=
  decide (a.x0 ≤ f.x0 ∧ f.x1 ≤ a.x1 ∧ f.y0 = valueQ a f.x0 ∧ f.slope = a.slope)

/-- Check a subdivision of a polygonal transfer, with equality of the entire
closed input domain and of each affine formula on its restricted segment. -/
def refines (base fine : List Segment) : Bool :=
  chain base && (chain fine && (decide (support? base = support? fine) &&
    fine.all (fun f => base.any (restriction f))))

private theorem restricted_graph {base : List Segment} {f : Segment}
    (ok : base.any (restriction f) = true) (x : ℝ) (pos : inside (f.x0,f.x1) x) :
    graph base x (f.value x) := by
  obtain ⟨a,ha,rule⟩ := List.any_eq_true.mp ok
  obtain ⟨starts,ends,offset,slope⟩ := of_decide_eq_true rule
  have offsetEq : (f.y0 : ℝ) = a.value f.x0 := by
    simpa only [cast_valueQ] using congrArg (fun t : ℚ => (t : ℝ)) offset
  have slopeEq : (f.slope : ℝ) = (a.slope : ℝ) := by exact_mod_cast slope
  refine ⟨a,ha,⟨(by exact_mod_cast starts : (a.x0 : ℝ) ≤ f.x0).trans pos.1,
    pos.2.trans (by exact_mod_cast ends)⟩,?_⟩
  simp only [Segment.value] at offsetEq ⊢
  rw [offsetEq,slopeEq]
  ring

/-- A checked refinement changes neither transfer outputs nor input coverage,
including at knots and on constant or decreasing segments. -/
theorem refinement_graph_iff {base fine : List Segment} (ok : refines base fine = true)
    (x y : ℝ) : graph fine x y ↔ graph base x y := by
  simp only [refines,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨orderedBase,orderedFine,same,pieces⟩ := ok
  constructor
  · rintro ⟨f,hf,atF,rfl⟩
    exact restricted_graph (pieces f hf) x atF
  · intro original
    obtain ⟨f,hf,atF⟩ := common_cover orderedBase orderedFine same original
    exact ⟨f,hf,atF,graph_unique orderedBase (restricted_graph (pieces f hf) x atF) original⟩

def ordered (table : List Segment) : Bool := chain table

theorem checked_chart {first second flat : List Segment} (h : checked first second flat = true) :
    ordered flat = true ∧ support? flat = support? first := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.2.2.1,h.2.2.2.1.symm⟩

theorem ordered_total {table : List Segment} (valid : ordered table = true)
    {domain : Band} (registered : support? table = some domain) {x : ℝ} (input : inside domain x) :
    ∃! y : ℝ, graph table x y := by
  cases table with
  | nil => simp [support?] at registered
  | cons a rest =>
    have eq : (a.x0,lastX a rest) = domain := Option.some.inj registered
    obtain ⟨s,hs,pos⟩ := cover_from a rest valid x (eq.symm ▸ input)
    have existsValue : graph (a :: rest) x (s.value x) := ⟨s,hs,pos,rfl⟩
    exact ⟨s.value x,existsValue,fun _ other => graph_unique valid other existsValue⟩

/-- Every input on the original closed chart has exactly one composed output. -/
theorem checked_total {first second flat : List Segment} (h : checked first second flat = true)
    {domain : Band} (registered : support? first = some domain) {x : ℝ} (input : inside domain x) :
    ∃! y : ℝ, graph flat x y :=
  ordered_total (checked_chart h).1 ((checked_chart h).2.trans registered) input

#print axioms checked_graph_iff
#print axioms checked_total
#print axioms refinement_graph_iff
end SciCert.UQ.ProxyCalibrationComposition
