import GTAll.QuenchedFrozenPhaseVarianceIdentity
namespace GTAll.Service
open Finset Filter MeasureTheory GTAll.Revealment

/-- Integrated bias--variance identity with the same unobserved original
edges inside each shared-clock fibre. The clock distribution is arbitrary. -/
theorem shared_clock_cube_phase_identity {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
    (p : I → ℝ) (hp : ∀ i,0<p i ∧ p i<1)
    (η : Measure Ω) [IsProbabilityMeasure η] (Z : Bits I → Ω → ℂ)
    (zm : ∀ b,Measurable (Z b)) (zb : ∀ b ω,‖Z b ω‖≤1) (γ : ℂ) :
    let Q := cube p hp
    let m ω := ∫ b,Z b ω ∂Q
    (∫ ω,∫ b,‖Z b ω-γ‖^2 ∂Q ∂η)=
      (∫ ω,varianceC p (fun b => Z b ω) ∂η)+(∫ ω,‖m ω-γ‖^2 ∂η) := by
  intro Q m
  letI : IsProbabilityMeasure Q := by dsimp only [Q]; infer_instance
  have mm : Measurable m := by
    simp only [m,integral_fintype _ Integrable.of_finite]
    exact Finset.measurable_sum _ (fun b _ => (zm b).const_smul _)
  have mb ω : ‖m ω‖≤1 := (norm_integral_le_integral_norm _).trans
    ((integral_mono Integrable.of_finite (integrable_const (1:ℝ)) (fun b => zb b ω)).trans_eq (by simp))
  have square (f g : Ω → ℂ) (fm : Measurable f) (gm : Measurable g) {M N : ℝ}
      (fb : ∀ ω,‖f ω‖≤M) (gb : ∀ ω,‖g ω‖≤N) : Integrable (fun ω => ‖f ω-g ω‖^2) η :=
    (integrable_const ((M+N)^2)).mono' ((fm.sub gm).norm.pow_const 2).aestronglyMeasurable
      (.of_forall (fun ω => (Real.norm_of_nonneg (sq_nonneg _)).le.trans
        (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add (fb ω) (gb ω))) 2)))
  have meanInt := square m (fun _ => γ) mm measurable_const mb (fun _ => le_refl ‖γ‖)
  have vi : Integrable (fun ω => varianceC p (fun b => Z b ω)) η := by
    apply integrable_finset_sum
    intro b _
    apply Integrable.const_mul
    have h := square (Z b) m (zm b) mm (zb b) mb
    simpa only [m,Q,←complex_mean_cube p hp] using h
  rw [←integral_add vi meanInt]
  exact integral_congr_ae (.of_forall (fun ω => original_cube_phase_variance_identity p hp (fun b => Z b ω) γ))
end GTAll.Service
