import SciCert.UQ.StratigraphicJointForecast
import SciCert.UQ.StratigraphicReadingScore

/-! Score the original joint forecast by the conjunction of the released
readings' inclusive interval events in canonical coordinates. -/
namespace SciCert.UQ.StratigraphicJointReadingScore

open AffinePolygonMoments (Band)
open StratigraphicPosteriorOriginals (mapM_output mapM_projection)
open StratigraphicPredictivePosterior (Registration)
open StratigraphicReadingScore (Readings)

abbrev Rectangle := List (String × Band)
abbrev Events := List (String × Bool)

private def intervals (registered : List Registration) : Rectangle :=
  registered.map fun item => (item.instrument.name,item.instrument.interval)

/-- All original archives must define the same observable event. -/
def canonicalRectangle (registered : List (String × List Registration)) : Option Rectangle := do
  let (_,first) ← registered.head?
  let rectangle := intervals first
  guard (2 ≤ rectangle.length ∧ (rectangle.map Prod.fst).Nodup)
  guard (registered.all (fun row => decide (intervals row.2 = rectangle)))
  return rectangle

private def readingEvent (actual : Readings) (entry : String × Band) : Option (String × Bool) :=
  (actual.lookup entry.1).map fun y => (entry.1,decide (entry.2.1 ≤ y ∧ y ≤ entry.2.2))

def events (registered : List (String × List Registration)) (actual : Readings) : Option Events :=
  (canonicalRectangle registered).bind fun rectangle =>
    if (actual.map Prod.fst).Nodup ∧ List.Perm (actual.map Prod.fst) (rectangle.map Prod.fst)
    then rectangle.mapM (readingEvent actual)
    else none

def Sound (registered : List (String × List Registration)) (actual : Readings) (rows : Events) : Prop :=
  ∃ rectangle, canonicalRectangle registered = some rectangle ∧
    (actual.map Prod.fst).Nodup ∧ List.Perm (actual.map Prod.fst) (rectangle.map Prod.fst) ∧
    rows.map Prod.fst = rectangle.map Prod.fst ∧
    ∀ name hit, (name,hit) ∈ rows → ∃ band y, (name,band) ∈ rectangle ∧
      actual.lookup name = some y ∧ (hit = true ↔ band.1 ≤ y ∧ y ≤ band.2)

theorem events_sound {registered : List (String × List Registration)} {actual : Readings} {rows : Events}
    (computed : events registered actual = some rows) : Sound registered actual rows := by
  unfold events at computed
  obtain ⟨rectangle,selected,built⟩ := Option.bind_eq_some_iff.mp computed
  split at built
  next complete =>
    refine ⟨rectangle,selected,complete.1,complete.2,?_,?_⟩
    · refine mapM_projection _ rectangle built Prod.fst Prod.fst ?_
      intro entry result read
      unfold readingEvent at read
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp read
      rfl
    · intro name hit member
      obtain ⟨⟨label,band⟩,inRectangle,read⟩ := mapM_output _ rectangle built member
      unfold readingEvent at read
      obtain ⟨y,observed,result⟩ := Option.map_eq_some_iff.mp read
      have same := result
      have sameName : label = name := congrArg Prod.fst same
      have sameHit : decide (band.1 ≤ y ∧ y ≤ band.2) = hit := congrArg Prod.snd same
      subst label
      exact ⟨band,y,inRectangle,observed,by rw [← sameHit,decide_eq_true_eq]⟩
  next => simp at built

#print axioms events_sound
end SciCert.UQ.StratigraphicJointReadingScore
