import GTAll.ReferenceSeparationScales
import GTAll.ReferenceEnvironmentData

namespace GTAll.Quenched
open MeasureTheory Real Filter Topology

/-- A budget tight at Gaussian width lies in the larger center tolerance
of the physical mask with probability tending to one. The Gaussian-width
cutoff is allowed to depend on the tail probability. -/
theorem original_center_mask_of_tight_coordinates
    (P : ∀ n,Measure (ReferenceInput n)) [∀ n,IsProbabilityMeasure (P n)]
    {d q : ℕ → ℝ} {B qmin C_m : ℝ} (bp : 0<B) (qp : 0<qmin) (mp : 0<C_m)
    (pos : ∀ᶠ n in atTop,0<d n) (qlo : ∀ᶠ n in atTop,qmin≤q n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (a kH : EnvironmentPoint → ℝ)
    (tight : ∀ ε>0,∃ X>0,∀ᶠ n : ℕ in atTop,
      (P n).real {z | X < |(a ⟨n,z⟩-kH ⟨n,z⟩)/sqrt (n/(q n*(d n)^3))|} < ε) :
    ∀ᶠ e : EnvironmentPoint in environmentFilter P,
      |a e-kH e|≤B*e.1/(d e.1)^4/(log e.1)^5/C_m := by
  change Tendsto (fun n : ℕ => (P n).real {z | ¬ |a ⟨n,z⟩-kH ⟨n,z⟩|≤B*n/(d n)^4/(log n)^5/C_m}) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨X,xp,tail⟩ := tight ε ep
  have fit := physical_log_width_negligible 5 bp qp pos lower upper (X*C_m)⁻¹ (inv_pos.mpr (mul_pos xp mp))
  have lg := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [pos,qlo,tail,fit,eventually_gt_atTop (0:ℕ),lg.eventually_gt_atTop 0] with n dp qn ht hfit nz lp
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have qpos := qp.trans_le qn
  let w := sqrt (n/(q n*(d n)^3))
  let H := B*n/(d n)^4
  have wp : 0<w := by dsimp only [w]; positivity
  have hp : 0<H := by dsimp only [H]; positivity
  have price : X*w ≤ H/(log n)^5/C_m := by
    have v := (div_lt_iff₀ hp).mp (hfit (q n) qn)
    change w*(log n)^5 < (X*C_m)⁻¹*H at v
    have v' : w*(log n)^5*(X*C_m)<H := (lt_div_iff₀ (mul_pos xp mp)).mp
      (by simpa only [div_eq_inv_mul] using v)
    apply (le_div_iff₀ mp).mpr
    apply (le_div_iff₀ (pow_pos lp 5)).mpr
    change X*w*C_m*(log (n:ℝ))^5≤H
    nlinarith only [v']
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  apply lt_of_le_of_lt _ ht
  refine measureReal_mono ?_ (measure_ne_top (P n) _)
  intro z bad
  change X < |(a ⟨n,z⟩-kH ⟨n,z⟩)/w|
  apply lt_of_not_ge
  intro close
  have normalized : |a ⟨n,z⟩-kH ⟨n,z⟩|/w≤X := by
    simpa only [abs_div,abs_of_pos wp] using close
  exact bad (((div_le_iff₀ wp).mp normalized).trans price)

end GTAll.Quenched
