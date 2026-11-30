import GTAll.ReferenceWeightedFactors
import GTAll.QueueOriginalModulus

namespace GTAll.Service
open MeasureTheory Finset ProbabilityTheory GTAll.Quenched GTAll.Marks GTAll.Revealment GTAll.GaussianLimit
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- The actual reference field at a fixed exposed environment, seed set and
durations. Its distribution is exactly a centered weighted Bernoulli sum,
including seeded components (which have weight zero). -/
theorem physical_reference_factors (M : Model V C) (g : Geometry M) (pos : ∀ v∈M.slow,0<M.threshold v)
    (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup) (fix : ∀ a∈order,M.component a.2=some a.1)
    (f h : ℕ) (room : h≤f) {p : ℝ} (hp : 0<p) (p1 : p<1) (α : ℝ) :
    let n := Fintype.card V
    let z (c : C) := (members M c).card
    let s := initial order ∅
    let I := PhysicalCell V f n
    let D := randomEdges M.slow
    let P := Measure.pi (fun _ : ↥D ⊕ I => coin p p1.le)
    let U (x : (↥D ⊕ I) → Bool) := wordColumns M (physicalWord M (liftFree D (fun e => x (.inl e))) f n s (fun i => x (.inr i)))
    let X x := α*((ordinaryMass z s.seen f (U x) h:ℝ)-expectedMass M s.seen p h)
    let b c := (cube (fun _ : Fin f × Fin (z c) => p) (fun _ => ⟨hp,p1⟩)).map
      (fun u => decide (columnTime f (z c) u≤h))
    let a c := if c∈s.seen then 0 else α*z c
    (∀ c,(b c).real {true}=1-(1-p)^(h*z c)) ∧
      P.map X=(Measure.pi b).map (weightedBernoulli b a) := by
  intro n z s I D P U X b a
  let Q c := cube (fun _ : Fin f × Fin (z c) => p) (fun _ => ⟨hp,p1⟩)
  let B c (u : Bits (Fin f × Fin (z c))) := decide (columnTime f (z c) u≤h)
  let B' (u : ∀ c,Bits (Fin f × Fin (z c))) (c : C) := B c (u c)
  have param (c : C) : (b c).real {true}=1-(1-p)^(h*z c) := by
    change ((Q c).map (B c)).real _=_
    rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton true)]
    have eq : (B c) ⁻¹' ({true}:Set Bool)={x | h<columnTime f (z c) x}ᶜ := by ext x; simp [B,not_lt]
    rw [eq,measureReal_compl MeasurableSet.of_discrete,measureReal_univ_eq_one]
    exact congrArg (fun t : ℝ => 1-t) (column_no_hit_probability f (z c) h room hp p1)
  refine ⟨param,?_⟩
  have rows : P.map U=Measure.pi Q := (original_physical_row_laws M g pos f order uniq fix (coin p p1.le)).1
  letI (c : C) : IsProbabilityMeasure (b c) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have hits : (Measure.pi Q).map B'=Measure.pi b :=
    (measurePreserving_pi Q b (fun c => (show MeasurePreserving (B c) (Q c) (b c) from ⟨measurable_of_countable _,rfl⟩))).map_eq
  have path (x) : X x=weightedBernoulli b a (B' (U x)) := by
    dsimp only [X,ordinaryMass,expectedMass,weightedBernoulli]
    rw [Nat.cast_sum,←sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro c _
    by_cases seed : c∈s.seen
    · simp [a,seed,z]
    · by_cases hit : columnTime f (z c) (U x c)≤h
      · dsimp only [z] at hit
        simp [a,seed,B',B,param,z,hit]; ring
      · dsimp only [z] at hit
        simp [a,seed,B',B,param,z,hit]; ring
  rw [←hits,←rows,Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_map ((measurable_of_countable _).comp (measurable_of_countable B')) (measurable_of_countable U)]
  exact congrArg (fun F => P.map F) (funext path)

end GTAll.Service
