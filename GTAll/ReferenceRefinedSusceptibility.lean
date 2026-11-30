import GTAll.ReferenceEnvironmentData
import GTAll.DeadlineMaskRates

namespace GTAll.Quenched
open Finset MeasureTheory Filter Topology Real GTAll.Marks

/-- The empirical susceptibility satisfies the logarithmically refined
mask bound in probability. The count-band radius and conditional
Chebyshev threshold both shrink as log⁻³ n on the original sample. -/
theorem original_refined_susceptibility {d : ℕ → ℝ} {c : ℝ} (cp : 0<c)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) :
    ∀ ε>0,∀ᶠ i : EnvironmentPoint in environmentFilter (referenceEnvironmentLaw ν μ),
      |empiricalPower 2 i/i.1-1/c|≤ε/(log i.1)^2 := by
  intro ε ep
  let ℓ (n : ℕ) := log (n:ℝ)
  let b (n : ℕ) := ((ℓ n)^3)⁻¹
  let C : ℝ := 192/(c/2)^5+61440/(c/2)^9
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lg : Tendsto ℓ atTop atTop := tendsto_log_atTop.comp ns
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp lg
  have bz : Tendsto b atTop (𝓝 0) := by simpa only [b,Function.comp_apply,←inv_pow,zero_pow (by decide : 3≠0)] using inv.pow 3
  have p₂ := deadline_mask_small_terms 2 pos lower upper
  have p₆ := (deadline_mask_small_terms 6 pos lower upper).2
  have p₄ := (deadline_mask_small_terms 0 pos lower upper).2 4 (by decide)
  simp only [pow_zero,mul_one] at p₄
  have a := ((p₂.2 4 (by decide)).const_mul (2/(c/2)^4)).add
    ((p₂.1.const_mul (2*c/(c/2))).add (inv.const_mul (1/((c/2)*c)+1)))
  simp only [mul_zero,zero_add,add_zero] at a
  have pay := (p₆ 3 (by decide)).add ((p₆ 4 (by decide)).const_mul C)
  simp only [mul_zero,add_zero] at pay
  change Tendsto (fun n => (referenceEnvironmentLaw ν μ n).real
    {z | ¬|empiricalPower 2 ⟨n,z⟩/n-1/c|≤ε/(ℓ n)^2}) atTop (𝓝 0)
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ pay
  filter_upwards [pos,label,edge,ns.eventually_gt_atTop 0,lg.eventually_gt_atTop 0,
    bz.eventually (gt_mem_nhds (half_pos cp)),a.eventually (gt_mem_nhds ep),
    p₄.eventually (gt_mem_nhds (pow_pos (half_pos cp) 3))] with n dp lab ed np lp small fit fourth
  have nz : 0<n := by exact_mod_cast np
  have bp : 0<b n := inv_pos.mpr (pow_pos lp 3)
  have priced := original_component_tails n n nz (ν n) (μ n) cp dp bp small.le bp ed lab ((div_le_iff₀ np).mp fourth.le)
  have budget : componentBias₂ n (d n) (c/2) (b n) c+b n≤ε/(ℓ n)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos lp)).mpr
    refine Eq.trans_le ?_ fit.le
    change (componentBias₂ n (d n) (c/2) (b n) c+b n)*(ℓ n)^2=
      2/(c/2)^4*((d n)^4*(ℓ n)^2/n)+
        (2*c/(c/2)*((ℓ n)^2/d n)+(1/((c/2)*c)+1)*(ℓ n)⁻¹)
    dsimp only [componentBias₂,b]
    field_simp [lp.ne',np.ne',dp.ne',cp.ne']; ring
  refine le_trans ?_ (priced.trans_eq ?_)
  · apply measureReal_mono
    intro z hz
    exact Or.inl (budget.trans (le_of_lt (lt_of_not_ge hz)))
    exact measure_ne_top (referenceEnvironmentLaw ν μ n) _
  · dsimp only [b,ℓ]; simp only [div_pow,inv_pow,div_inv_eq_mul]; ring
end GTAll.Quenched
