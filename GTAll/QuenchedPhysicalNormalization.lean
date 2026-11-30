import GTAll.ReferenceOriginalFactors
import GTAll.ReferenceWeightedSecondMoment
import GTAll.NormalizedEntry
namespace GTAll.Service
open MeasureTheory Finset GTAll.Quenched GTAll.Marks GTAll.Revealment GTAll.GaussianLimit GTAll.Energy
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- Exact endpoint price for removing the inverse-survival factor on the
completed original word, at every fixed choice of delays and seeds. -/
theorem original_normalization_second_moment (M : Model V C) (g : Geometry M)
    (pos : ∀ v∈M.slow,0<M.threshold v) (order : List (C×V))
    (uniq : (order.map Prod.snd).Nodup) (fix : ∀ a∈order,M.component a.2=some a.1)
    (f h : ℕ) (room : h≤f) {p : ℝ} (hp : 0<p) (p1 : p<1) :
    let z (c : C) := (members M c).card
    let s := initial order ∅
    let I := PhysicalCell V f (Fintype.card V)
    let D := randomEdges M.slow
    let P := Measure.pi (fun _ : ↥D ⊕ I => coin p p1.le)
    let U (x : (↥D ⊕ I) → Bool) := wordColumns M (physicalWord M (liftFree D (fun e => x (.inl e))) f
      (Fintype.card V) s (fun i => x (.inr i)))
    let surv c := survivalFactor p (z c) h
    let a c := if c∈s.seen then 0 else (z c:ℝ)*(1/surv c-1)
    let hit x c : ℝ := if columnTime f (z c) (U x c)≤h then 1 else 0
    let V₀ x := ∑ c,if c∈s.seen then 0 else (z c:ℝ)*normalizedEntry p (z c) h (hit x c)
    let Z x := (ordinaryMass z s.seen f (U x) h:ℝ)-expectedMass M s.seen p h
    (∫ x,(V₀ x-Z x)^2 ∂P)=∑ c,(1-surv c)*surv c*(a c)^2 := by
  intro z s I D P U surv a hit V₀ Z
  let Q c := cube (fun _ : Fin f × Fin (z c) => p) (fun _ => ⟨hp,p1⟩)
  let B c (v : Bits (Fin f × Fin (z c))) := decide (columnTime f (z c) v≤h)
  let b c := (Q c).map (B c)
  let B' (u : ∀ c,Bits (Fin f × Fin (z c))) (c : C) := B c (u c)
  letI (c : C) : IsProbabilityMeasure (b c) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have param (c : C) : (b c).real {true}=1-surv c := by
    simpa only [surv,survivalFactor,Nat.mul_comm] using
      (physical_reference_factors M g pos order uniq fix f h room hp p1 1).1 c
  have rows : P.map U=Measure.pi Q := (original_physical_row_laws M g pos f order uniq fix (coin p p1.le)).1
  have hits : (Measure.pi Q).map B'=Measure.pi b :=
    (measurePreserving_pi Q b (fun c => (show MeasurePreserving (B c) (Q c) (b c) from ⟨measurable_of_countable _,rfl⟩))).map_eq
  have path (x) : V₀ x-Z x=weightedBernoulli b a (B' (U x)) := by
    unfold weightedBernoulli
    dsimp only [V₀,Z,ordinaryMass,expectedMass]
    rw [Nat.cast_sum,←sum_sub_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro c _
    rw [param]
    by_cases seed : c∈s.seen
    · simp [seed,a,z]
    · have sf : surv c=(1-p)^(h*z c) := by simp [surv,survivalFactor,Nat.mul_comm]
      by_cases entry : columnTime f (z c) (U x c)≤h
      · simp only [seed,entry,or_true,if_true,if_false,Nat.cast_zero,hit,B',B,decide_true,a,normalizedEntry]
        change _*( (1-(1-surv c))/surv c)-((z c:ℝ)-_)=_
        rw [←sf]; ring
      · simp only [seed,entry,or_false,if_false,Nat.cast_zero,hit,B',B,decide_false,a,normalizedEntry]
        change _*((0-(1-surv c))/surv c)-(0-_)=_
        rw [←sf]
        simp [z]; ring
  have law : P.map (fun x => V₀ x-Z x)=(Measure.pi b).map (weightedBernoulli b a) := by
    rw [←hits,←rows,Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      Measure.map_map ((measurable_of_countable _).comp (measurable_of_countable B')) (measurable_of_countable U)]
    exact congrArg (fun F => P.map F) (funext path)
  have moment := (weighted_bernoulli_second_moment b a).2
  rw [←law,integral_map (measurable_of_countable _).aemeasurable (continuous_pow 2 (M:=ℝ)).aestronglyMeasurable] at moment
  simpa only [param,sub_sub_cancel] using moment
end GTAll.Service
