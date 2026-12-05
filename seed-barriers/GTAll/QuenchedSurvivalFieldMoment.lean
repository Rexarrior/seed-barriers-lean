import GTAll.ReferenceWeightedSecondMoment
import GTAll.ExactColumnMean
import GTAll.NormalizedEntry
namespace GTAll.Quenched
open MeasureTheory Finset GTAll.Energy GTAll.GaussianLimit GTAll.Revealment
open Classical

/-- Exact fixed-rank variance of the weighted, heterogeneous,
inverse-survival normalized field on the product of completed columns. -/
theorem normalized_column_field_moment {C : Type*} [Fintype C] (z : C → ℕ) (a : C → ℝ)
    (f h : ℕ) (hf : h≤f) {p : ℝ} (hp : 0<p) (p1 : p<1) :
    let Q c := cube (fun _ : Fin f × Fin (z c) => p) (fun _ => ⟨hp,p1⟩)
    let X (x : ∀ c,Bits (Fin f × Fin (z c))) := ∑ c,a c*
      normalizedEntry p (z c) h (if columnTime f (z c) (x c)≤h then 1 else 0)
    (∫ x,(X x)^2 ∂Measure.pi Q)=∑ c,(a c)^2*((survivalFactor p (z c) h)⁻¹-1) := by
  intro Q X
  let s c := survivalFactor p (z c) h
  have sn (c) : 0<s c := pow_pos (sub_pos.mpr p1) _
  let B c (u : Bits (Fin f × Fin (z c))) := decide (columnTime f (z c) u≤h)
  let b c := (Q c).map (B c)
  let B' (x : ∀ c,Bits (Fin f × Fin (z c))) (c : C) := B c (x c)
  letI (c : C) : IsProbabilityMeasure (b c) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have param c : (b c).real {true}=1-s c := by
    change ((Q c).map (B c)).real _=_
    rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton true)]
    have e : (B c) ⁻¹' ({true}:Set Bool)={u | h<columnTime f (z c) u}ᶜ := by ext x; simp [B,not_lt]
    rw [e,measureReal_compl MeasurableSet.of_discrete,measureReal_univ_eq_one]
    simpa only [s,survivalFactor,Nat.mul_comm,Q] using congrArg (fun v : ℝ => 1-v)
      (column_no_hit_probability f (z c) h hf hp p1)
  have mapB : (Measure.pi Q).map B'=Measure.pi b :=
    (measurePreserving_pi Q b (fun c => (show MeasurePreserving (B c) (Q c) (b c) from ⟨measurable_of_countable _,rfl⟩))).map_eq
  let F := weightedBernoulli b (fun c => a c/s c)
  have eq (x) : F (B' x)=X x := by
    apply sum_congr rfl
    intro c _
    rw [param]
    by_cases hit : columnTime f (z c) (x c)≤h
    · simp [B',B,hit,normalizedEntry,s]; ring
    · simp [B',B,hit,normalizedEntry,s]; ring
  have mom := (weighted_bernoulli_second_moment b (fun c => a c/s c)).2
  change (∫ y : ℝ,y^2 ∂(Measure.pi b).map F)=_ at mom
  rw [integral_map (measurable_of_countable F).aemeasurable (continuous_pow 2 (M:=ℝ)).aestronglyMeasurable,
    ←mapB,integral_map (measurable_of_countable B').aemeasurable (measurable_of_countable _).aestronglyMeasurable] at mom
  simp only [eq,param,sub_sub_cancel] at mom
  apply mom.trans
  apply sum_congr rfl
  intro c _
  change (1-s c)*s c*(a c/s c)^2=(a c)^2*((s c)⁻¹-1)
  field_simp [(sn c).ne']
  ring
end GTAll.Quenched
