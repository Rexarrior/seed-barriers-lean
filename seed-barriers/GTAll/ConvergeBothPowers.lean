import GTAll.ConvergeOriginalLaw
import GTAll.ConvergeWindowRates

namespace GTAll.Quenched
open MeasureTheory ProbabilityTheory GTAll.Marks Filter Topology
open Classical

/-- Both unconditional convergences in probability, on varying original
threshold and edge spaces. The exceptional event is the union of deviations
of the two power sums the manuscript specifies. -/
theorem original_component_convergences {d : ℕ → ℝ} {c : ℝ} (cp : 0<c)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    {ε : ℝ} (ep : 0<ε) :
    let P (n : ℕ) := (Measure.pi (fun _ : Fin n => ν n)).prod (Measure.pi (fun _ : Address n (Fin n) => μ n))
    let X (n j : ℕ) (z : (Fin n → ℕ) × (Address n (Fin n) → Bool)) := ordinaryPower ((graph z.2).induce {v | z.1 v=1}) j
    Tendsto (fun n => (P n).real {z | ε≤|X n 2 z/n-1/c| ∨ ε≤|X n 3 z/(n*(d n)^2)-1/c^3|}) atTop (𝓝 0) := by
  obtain ⟨growth,r4,r3⟩ := component_window_rates pos lower upper
  let a := c/2
  let t := ε/2
  let v (n : ℕ) := (d n)^3/(n:ℝ)
  let s (n : ℕ) := Real.sqrt (v n)
  let b (n : ℕ) := Real.sqrt (s n)
  have ap : 0<a := half_pos cp
  have tp : 0<t := half_pos ep
  have ns : ∀ᶠ n : ℕ in atTop,0<n := eventually_gt_atTop 0
  have rv : Tendsto v atTop (𝓝 0) := r3
  have rs : Tendsto s atTop (𝓝 0) := by simpa [s] using rv.sqrt
  have rb : Tendsto b atTop (𝓝 0) := by simpa [b] using rs.sqrt
  have ri : Tendsto (fun n => (d n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp growth
  have lean₂ : Tendsto (fun n : ℕ => componentBias₂ n (d n) a (b n) c) atTop (𝓝 0) := by
    have base := (((r4.const_mul (2/a^4)).add (ri.const_mul (2*c/a))).add (rb.div_const (a*c)))
    simp only [mul_zero,zero_add,zero_div] at base
    exact base.congr (fun n => by unfold componentBias₂; ring)
  have lean₃ : Tendsto (fun n : ℕ => componentBias₃ n (d n) a (b n) c) atTop (𝓝 0) := by
    have base := (((r4.const_mul (3461/a^6)).add (ri.const_mul (2*c/a^3))).add ((rb.const_mul (7*c^2)).div_const (a^3*c^3)))
    simp only [mul_zero,zero_add,zero_div] at base
    exact base.congr (fun n => by unfold componentBias₃; ring)
  have vanish := rs.add ((r4.const_mul (192/a^5+61440/a^9)).div_const (t^2))
  simp only [mul_zero,zero_div,add_zero] at vanish
  dsimp only
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => measureReal_nonneg)) _ vanish
  filter_upwards [ns,pos,label,edge,rb.eventually (gt_mem_nhds ap),r4.eventually (gt_mem_nhds (pow_pos ap 3)),
    lean₂.eventually (gt_mem_nhds tp),lean₃.eventually (gt_mem_nhds tp)] with n nz nd law prob band scale two three
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have vn : 0<v n := div_pos (pow_pos nd _) np
  have sn : 0<s n := Real.sqrt_pos.mpr vn
  have bn : 0<b n := Real.sqrt_pos.mpr sn
  have pay := original_component_tails n n nz (ν n) (μ n) cp nd bn band.le tp prob law ((div_le_iff₀ np).mp scale.le)
  have small : v n/(b n)^2=s n := by
    rw [show (b n)^2=s n from Real.sq_sqrt sn.le,div_eq_iff sn.ne']
    exact (by simpa only [sq] using (Real.sq_sqrt vn.le).symm)
  apply le_trans _ (pay.trans_eq (congrArg (fun r => r+(192/a^5+61440/a^9)*((d n)^4/n)/t^2) small))
  apply measureReal_mono (h₂:=measure_ne_top _ _)
  intro z bug
  rcases bug with m|m
  · left; exact (show componentBias₂ n (d n) a (b n) c+t≤ε by linarith only [two,show t=ε/2 from rfl]).trans m
  · right; exact (show componentBias₃ n (d n) a (b n) c+t≤ε by linarith only [three,show t=ε/2 from rfl]).trans m

end GTAll.Quenched
