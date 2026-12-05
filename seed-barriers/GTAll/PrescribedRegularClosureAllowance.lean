import GTAll.PrescribedRegularUniformCompletion
import GTAll.PrescribedProportionalDeficiency
namespace GTAll.Prescribed
open Finset Set Filter Topology Real MeasureTheory

/-- Select the allowed tolerance 1/d in the regular full-closure argument.
Its physical cost is n/d⁴, which diverges at the exact sparsity of the
Brownian window, and the fraction missed tends to zero. -/
theorem regular_full_allowance (D : ℕ → ℕ) (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (β : ℝ)
    (dg : Tendsto (fun n => (D n:ℝ)) atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (D n:ℝ)^4/n) atTop (𝓝 0))
    (loss : Tendsto (fun n => binomialDeficiency (fun _ : Fin n => D n) β (ν n)) atTop (𝓝 0)) :
    let e (n : ℕ) := (D n:ℝ)⁻¹
    let r (n : ℕ) := (n:ℝ)*binomialDeficiency (fun _ : Fin n => D n) β (ν n)+n*e n
    (∀ᶠ n in atTop,0<e n) ∧ Tendsto e atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => n*(e n)^2/(D n:ℝ)^2) atTop atTop ∧
    (∀ᶠ n in atTop,0≤r n) ∧ Tendsto (fun n : ℕ => r n/n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (D n:ℝ)^2/n) atTop (𝓝 0) := by
  intro e r
  have inv : Tendsto e atTop (𝓝 0) := tendsto_inv_atTop_zero.comp dg
  have dp := dg.eventually_gt_atTop 0
  have nn := eventually_gt_atTop (0:ℕ)
  have lim : Tendsto (fun n : ℕ => (n:ℝ)/(D n:ℝ)^4) atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    let C := max m 1
    have cp : 0<C := zero_lt_one.trans_le (le_max_right _ _)
    filter_upwards [sparse.eventually (gt_mem_nhds (inv_pos.mpr cp)),dp,nn] with n near pos nz
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    apply (le_max_left m 1).trans
    apply (le_div_iff₀ (pow_pos pos 4)).mpr
    have s := (div_lt_iff₀ np).mp near
    change C*↑(D n)^4≤(n:ℝ)
    have s' := mul_lt_mul_of_pos_left s cp
    simpa only [←mul_assoc,mul_inv_cancel₀ cp.ne',one_mul] using s'.le
  refine ⟨dp.mono fun _ h => inv_pos.mpr h,inv,lim.congr' ?_,.of_forall (fun n => ?_),?_,?_⟩
  · filter_upwards [dp] with n pos
    dsimp only [e]
    rw [show (D n:ℝ)^4=(D n:ℝ)^2*(D n:ℝ)^2 by ring,inv_pow,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
    ring
  · change 0≤(n:ℝ)*((∑ i : Fin n,_)/n)+n*(D n:ℝ)⁻¹
    positivity
  · have add := loss.add inv
    rw [add_zero] at add
    apply add.congr'
    filter_upwards [nn] with n hp
    change _=(n*binomialDeficiency (fun _ : Fin n => D n) β (ν n)+n*e n)/n
    field_simp [Nat.cast_ne_zero.mpr hp.ne']; ring
  · apply squeeze_zero' (.of_forall fun n => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) _ sparse
    filter_upwards [dg.eventually_ge_atTop 1] with n big
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ big (by decide : 2≤4)) (Nat.cast_nonneg _)
end GTAll.Prescribed
