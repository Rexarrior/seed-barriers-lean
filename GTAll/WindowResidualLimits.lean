import GTAll.WindowResidualTargets
import GTAll.CubicEndpointLimit

namespace GTAll.ERCenter
open MeasureTheory GTAll.Rows GTAll.Marks GTAll.Clocks Real Filter Topology

/-- Asymptotic conditional-probability differences at the half, almost-full,
and full terminal targets. A fixed strict margin below one half is the
eventual form of the limsup hypothesis for η. -/
theorem original_residual_replacements (k : ∀ n,Fin (n+1)) {κ : ℝ} (_kp : 0<κ) (k1 : κ<1)
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)] :
    let η (n : ℕ) := ((ν n).prod (binomLaw (Fin ⌊κ*n⌋₊) (μ n))).real {z | z.2<z.1}
    let q (n u : ℕ) (z : (Fin n → ℕ) × (Address n (Fin n) → Bool)) := conditionalTerminal (k n) u (graph z.2) z.1
    let E (n u : ℕ) := ∫ z,(q n ⌈κ*n⌉₊ z-q n u z)^2
      ∂(Measure.pi (fun _ : Fin n => ν n)).prod (Measure.pi (fun _ : Address n (Fin n) => μ n))
    (κ<1/2 → (∃ a>0,∀ᶠ n in atTop,η n≤1/2-a) →
      Tendsto (fun n => E n ⌈(n:ℝ)/2⌉₊) atTop (𝓝 0)) ∧
    (Tendsto η atTop (𝓝 0) →
      Tendsto (fun n => E n ⌈(n:ℝ)-n*η n-(n:ℝ)^(2/3:ℝ)⌉₊) atTop (𝓝 0)) ∧
    (Tendsto (fun n : ℕ => (n:ℝ)*η n) atTop (𝓝 0) → Tendsto (fun n => E n n) atTop (𝓝 0)) := by
  intro η q E
  have ns := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp ns
  have decay := tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by norm_num : (-2:ℝ)<0)).mpr grow)
  have tiny := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp ns
  have frac (n : ℕ) (nz : 0<n) : (n:ℝ)^(2/3:ℝ)=n*(n:ℝ)^(-(1/3):ℝ) := by
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    rw [show (2/3:ℝ)=-(1/3)+1 by norm_num,rpow_add_one np.ne',mul_comm]
  have small (l : ℕ → ℕ) (order : ∀ᶠ n : ℕ in atTop,⌈κ*n⌉₊≤l n ∧ l n≤⌈(n:ℝ)-n*η n-(n:ℝ)^(2/3:ℝ)⌉₊) :
      Tendsto (fun n => E n (l n)) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _)) _ decay
    filter_upwards [eventually_gt_atTop (0:ℕ),order] with n nz le
    exact (original_residual_target_prices nz (k n) κ (ν n) (μ n)).1 _ le.1 le.2
  constructor
  · rintro half ⟨a,ap,margin⟩
    apply small
    filter_upwards [margin,tiny.eventually (gt_mem_nhds ap),eventually_gt_atTop (0:ℕ)] with n m t nz
    have np : 0≤(n:ℝ) := Nat.cast_nonneg _
    constructor
    · exact Nat.ceil_mono ((mul_le_mul_of_nonneg_right half.le np).trans_eq (by ring))
    · apply Nat.ceil_mono
      rw [frac n nz]
      have hh : η n+(n:ℝ)^(-(1/3):ℝ)≤1/2 := by linarith only [m,show (n:ℝ)^(-(1/3):ℝ)<a from t]
      linarith only [mul_le_mul_of_nonneg_left hh np,show (n:ℝ)*(η n+(n:ℝ)^(-(1/3):ℝ))=n*η n+n*(n:ℝ)^(-(1/3):ℝ) by ring]
  constructor
  · intro lim
    apply small
    have add := lim.add tiny
    rw [add_zero] at add
    filter_upwards [add.eventually (gt_mem_nhds (sub_pos.mpr k1)),eventually_gt_atTop (0:ℕ)] with n m nz
    refine ⟨Nat.ceil_mono ?_,le_rfl⟩
    rw [frac n nz]
    have pay := mul_le_mul_of_nonneg_left (show η n+(n:ℝ)^(-(1/3):ℝ)≤1-κ from m.le) (Nat.cast_nonneg n)
    nlinarith only [pay]
  · intro lim
    apply squeeze_zero' (.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _)) _ lim
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n nz
    have cap : ⌈κ*(n:ℝ)⌉₊≤n := Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg n) k1.le)
    apply ((original_residual_target_prices nz (k n) κ (ν n) (μ n)).2 cap).trans
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) measureReal_nonneg

end GTAll.ERCenter
