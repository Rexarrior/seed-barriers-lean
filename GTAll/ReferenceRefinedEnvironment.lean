import GTAll.ReferenceRefinedLabelAtom
import GTAll.ReferenceRefinedSusceptibility

namespace GTAll.Quenched
open MeasureTheory Finset Filter Topology Real

/-- All three logarithmically refined environmental inequalities in the
mask hold together on the original observed graph with probability
tending to one. The constants C and a₀ may be any fixed positive
numbers. The remaining three inequalities concern the seed sample. -/
theorem original_three_refined_bands {d : ℕ → ℝ} {c qmin : ℝ} (cp : 0<c) (qp : 0<qmin)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2}) (a₀ C : ℝ) (ap : 0<a₀) (Cp : 0<C) :
    ∀ᶠ e : EnvironmentPoint in environmentFilter (referenceEnvironmentLaw ν μ),
      let n := (e.1:ℝ)
      let D := d e.1
      let ℓ := log n
      let q₁ := (ν e.1).real {1}
      let q₂ := (ν e.1).real {2}
      |empiricalAtom 1 e-n*q₁|≤a₀*n/(C*D^2*ℓ^2) ∧
        |empiricalPower 2 e/n-1/c|≤a₀/ℓ^2 ∧ |empiricalAtom 2 e/(n*q₂)-1|≤a₀/ℓ^2 := by
  let P := referenceEnvironmentLaw ν μ
  have idx := environment_index_tendsto P
  have dg := (component_window_rates pos lower upper).1
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lg := tendsto_log_atTop.comp ns
  have one : ∀ᶠ n in atTop,(1/2:ℝ)/d n≤(ν n).real {1} := by
    filter_upwards [dg.eventually_ge_atTop (2*c),pos,label] with n big dp eq
    rw [eq]; apply div_le_div_of_nonneg_right _ dp.le
    have small : c/d n≤1/2 := (div_le_iff₀ dp).mpr (by linarith only [big])
    linarith
  have twice : ∀ᶠ n in atTop,qmin/d n≤(ν n).real {2} := by
    filter_upwards [dg.eventually_ge_atTop 1,two] with n dn q
    exact (div_le_self qp.le dn).trans q
  have oneB := refined_original_atom (by norm_num : (0:ℝ)<1/2) pos lower upper ν μ 1 one
  have twoB := refined_original_atom qp pos lower upper ν μ 2 twice
  have sus := original_refined_susceptibility cp pos lower upper ν μ label edge a₀ ap
  filter_upwards [oneB,twoB,sus,idx.eventually one,idx.eventually label,idx.eventually (dg.eventually_ge_atTop 1),
    idx.eventually (lg.eventually_gt_atTop 0),idx.eventually (lg.eventually_ge_atTop (C/a₀)),
    idx.eventually (lg.eventually_ge_atTop (1/a₀)),idx.eventually (ns.eventually_gt_atTop 0)] with e h m s low atom d1 lp lC la np
  let n := (e.1:ℝ)
  let D := d e.1
  let ℓ := log n
  let q := (ν e.1).real {1}
  change 0<ℓ at lp
  change 0<n at np
  change C/a₀≤ℓ at lC
  change 1/a₀≤ℓ at la
  change 1≤D at d1
  have dp := zero_lt_one.trans_le d1
  have qpos : 0<q := (div_pos (by norm_num : (0:ℝ)<1/2) dp).trans_le low
  have upperQ : q≤1/D := by rw [show q=(1-c/D)/D from atom]; exact div_le_div_of_nonneg_right (sub_le_self _ (div_nonneg cp.le dp.le)) dp.le
  have nq : 0<n*q := mul_pos np qpos
  have mult := mul_le_mul_of_nonneg_right h nq.le
  change |empiricalAtom 1 e/(n*q)-1| *(n*q)≤1/(D*ℓ^3)*(n*q) at mult
  have id : |empiricalAtom 1 e-n*q|=|empiricalAtom 1 e/(n*q)-1| *(n*q) := by
    have combine : empiricalAtom 1 e-n*q=(empiricalAtom 1 e/(n*q)-1)*(n*q) := by field_simp
    simpa only [div_mul_cancel₀ _ nq.ne',abs_mul,abs_of_pos nq] using congrArg abs combine
  refine ⟨(id.le.trans mult).trans ?_,s,m.trans ?_⟩
  · calc 1/(D*ℓ^3)*(n*q) ≤ 1/(D*ℓ^3)*(n*(1/D)) := by gcongr
         _ = (1/ℓ)*(n/(D^2*ℓ^2)) := by ring
         _ ≤ (a₀/C)*(n/(D^2*ℓ^2)) := by
           have rate : 1/ℓ≤a₀/C := (div_le_div_iff₀ lp Cp).mpr (by linarith only [(div_le_iff₀ ap).mp lC])
           exact mul_le_mul_of_nonneg_right rate (by positivity)
         _ = a₀*n/(C*D^2*ℓ^2) := by ring
  · have cost := (div_le_iff₀ ap).mp la
    have left : 1≤a₀*(D*ℓ) := le_trans (by simpa only [mul_comm] using cost)
      (by nlinarith only [mul_le_mul_of_nonneg_right d1 (mul_nonneg ap.le lp.le)])
    change 1/(D*ℓ^3)≤a₀/ℓ^2
    have rate : 1/(D*ℓ)≤a₀ := (div_le_iff₀ (mul_pos dp lp)).mpr left
    exact (show 1/(D*ℓ^3)=(1/(D*ℓ))/ℓ^2 by ring).trans_le (div_le_div_of_nonneg_right rate (sq_nonneg _))
end GTAll.Quenched
