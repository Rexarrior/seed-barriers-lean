import GTAll.QuenchedPrivateDelaySlices
namespace GTAll.Service
open Finset MeasureTheory GTAll.Energy GTAll.Revealment

/-- The Fourier mean of a complex function is its expectation under the
original biased bit law. -/
theorem complex_mean_cube {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (hp : ∀ i,0<p i ∧ p i<1) (f : Bits I → ℂ) :
    meanC p f=∫ b,f b ∂cube p hp := by
  apply Complex.ext
  · change expect p (fun b => (f b).re)=_
    rw [←cube_integral p hp]
    exact integral_re (show Integrable f (cube p hp) from Integrable.of_finite)
  · change expect p (fun b => (f b).im)=_
    rw [←cube_integral p hp]
    exact integral_im (show Integrable f (cube p hp) from Integrable.of_finite)

/-- Integrating the finite Fourier variance comparison over the actual
duration law pays the joint per-trial cap failure and the integrated
Dirichlet form. No mixing or independence of the field and cap event
is required. -/
theorem delay_integrated_phase_variance {I S Ω : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    (p : I → ℝ) (hp : ∀ i,0<p i ∧ p i<1)
    (σ : Measure S) (P : Measure Ω) [IsProbabilityMeasure σ] [IsProbabilityMeasure P]
    (Z : Bits I → Ω → ℂ) (zm : ∀ b,Measurable (Z b)) (norm : ∀ b w,‖Z b w‖≤1)
    (E : S → Set (Bits I × Ω)) (me : ∀ s,MeasurableSet (E s))
    (m : ℕ) {δ η : ℝ} (cap : ∀ s,((cube p hp).prod P).real (E s)≤η)
    (point : ∀ ω,varianceC p (fun b => Z b ω)≤m*(m+1:ℝ)*δ+
      8*(σ.prod (cube p hp)).real {z : S × Bits I | (z.2,ω)∈E z.1}+
      dirichlet p (fun b => Z b ω)/(m+1)) :
    Integrable (fun ω => varianceC p (fun b => Z b ω)) P ∧
    (∫ ω,varianceC p (fun b => Z b ω) ∂P)≤m*(m+1:ℝ)*δ+8*η+
      (∫ ω,dirichlet p (fun b => Z b ω) ∂P)/(m+1) := by
  let M ω := meanC p (fun b => Z b ω)
  have mm : Measurable M := by
    have eq : M=(fun ω => ∑ b : Bits I,(cube p hp).real {b} • Z b ω) := by
      funext ω
      rw [show M ω=_ from complex_mean_cube p hp (fun b => Z b ω),integral_fintype _ Integrable.of_finite]
    rw [eq]
    exact Finset.measurable_sum _ (fun b _ => (zm b).const_smul _)
  have mb ω : ‖M ω‖≤1 := by
    rw [show M ω=_ from complex_mean_cube p hp (fun b => Z b ω)]
    exact (norm_integral_le_integral_norm _).trans ((integral_mono Integrable.of_finite (integrable_const (1:ℝ))
      (fun b => norm b ω)).trans_eq (by simp))
  have vi : Integrable (fun ω => varianceC p (fun b => Z b ω)) P := by
    apply integrable_finset_sum
    intro b _
    apply Integrable.const_mul
    apply (integrable_const (4:ℝ)).mono' (((zm b).sub mm).norm.pow_const 2).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (norm b ω) (mb ω))) 2).trans_eq (by norm_num)
  obtain ⟨fi,price⟩ := private_delay_cap_slices σ (cube p hp) P E me cap
  have ei := phase_energy_integrable p P Z zm norm
  have bnd := integral_mono vi (((integrable_const (m*(m+1:ℝ)*δ)).add (fi.const_mul 8)).add (ei.div_const (m+1))) point
  refine ⟨vi,bnd.trans ?_⟩
  simp only [Pi.add_apply] at *
  let A := (m:ℝ)*(m+1)*δ
  let L (ω : Ω) := (σ.prod (cube p hp)).real {z : S × Bits I | (z.2,ω)∈E z.1}
  let H (ω : Ω) := dirichlet p (fun b => Z b ω)
  change (∫ ω,(A+8*L ω)+H ω/(m+1) ∂P)≤A+8*η+(∫ ω,H ω ∂P)/(m+1)
  rw [integral_add (f:=fun ω => A+8*L ω) (g:=fun ω => H ω/(m+1))
    ((integrable_const A).add (fi.const_mul 8)) (ei.div_const _),
    integral_add (f:=fun _ => A) (g:=fun ω => 8*L ω) (integrable_const A) (fi.const_mul 8),
    integral_const_mul,integral_div,integral_const,measureReal_univ_eq_one,one_smul]
  rw [integral_const_mul 8 L]
  exact add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left price (by norm_num : (0:ℝ)≤8)) _) _
end GTAll.Service
