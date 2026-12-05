import GTAll.ModelCountScales
import GTAll.ConvergeWindowRates
import GTAll.ConditionOnOrdinaryCount

namespace GTAll.Quenched
open MeasureTheory ProbabilityTheory GTAll.Marks Filter Topology
open Classical

/-- All count-conditioned assertions on the exact manuscript window, uniformly
over positive-probability count atoms. Constants depend only on the fixed slack
comparison a (and A for the maximum). Upper comparability is unnecessary. -/
theorem model_components_uniform {d : ℕ → ℝ}
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) {A a : ℝ} (ap : 0<a) (Ap : 0<A) :
    ∀ᶠ n : ℕ in atTop,∀ m≤n,
      0<(Measure.pi (fun _ : Fin n => ν n)).real {R | Fintype.card (Ordinary R)=m} →
      a/d n≤1-(m:ℝ)*(μ n).real {true} →
      let δ := 1-(m:ℝ)*(μ n).real {true}
      let P := (Measure.pi (fun _ : Fin n => ν n)).prod (Measure.pi (fun _ : Address n (Fin n) => μ n))
      let Aₘ := {R : Fin n → ℕ | Fintype.card (Ordinary R)=m}
      let Q := cond P (Aₘ ×ˢ Set.univ)
      let G (x : (Fin n → ℕ) × (Address n (Fin n) → Bool)) := (graph x.2).induce {v | x.1 v=1}
      let E (k) := ∫ x,ordinaryPower (G x) k ∂Q
      let Z (k) := variance (fun x => ordinaryPower (G x) k) Q
      (m:ℝ)/δ-E 2∈Set.Icc 0 (2/a^4*(d n)^4) ∧
      (m:ℝ)-δ^3*E 3∈Set.Icc 0 (3461*m*((d n)^4/(a^3*n))) ∧
      Z 2≤(192/a^5)*n*(d n)^4 ∧ Z 3≤(61440/a^9)*n*(d n)^8 ∧
      (∀ j : ℕ,E (j+2)≤((j+1).factorial:ℝ)*4^(j+1)/(2*a^(2*j+1))*n*(d n)^(2*j)) ∧
      Q.real {x | ∃ v : Ordinary x.1,(4*(A+1)/a^2)*(d n)^2*Real.log n<(ordinaryRootSize (G x) v:ℝ)}≤2*(n:ℝ)^(-A) := by
  obtain ⟨growth,h4,_⟩ := component_window_rates pos lower upper
  let C := 4*(A+1)/a^2
  have Cpos : 0<C := by dsimp [C]; positivity
  have logs : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),edge,growth.eventually_ge_atTop 1,
    logs.eventually_ge_atTop (2/C),h4.eventually (gt_mem_nhds (pow_pos ap 3))] with n hn en d1 log large
  intro m mn positive gap
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have dp : 0<d n := zero_lt_one.trans_le d1
  have core := original_count_scales n m (ν n) (μ n) positive np dp ap en gap ((div_le_iff₀ np).mp large.le)
  have enough : 2≤C*(d n)^2*Real.log n := by
    have L : 2≤C*Real.log n := (div_le_iff₀' Cpos).mp log
    have dn : 1≤(d n)^2 := one_le_pow₀ d1
    have cost := mul_le_mul_of_nonneg_left dn (mul_nonneg Cpos.le ((div_nonneg (by norm_num) Cpos.le).trans log))
    nlinarith only [L,cost]
  exact ⟨core.1,core.2.1,core.2.2.1,core.2.2.2.1,core.2.2.2.2,
    conditional_largest_ordinary n n m hn mn (ν n) (μ n) ap dp gap enough⟩

end GTAll.Quenched
