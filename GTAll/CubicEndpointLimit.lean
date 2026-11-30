import GTAll.CubicERGraph
import GTAll.CubicFailureLimit

namespace GTAll.CubicPassage
open Filter MeasureTheory GTAll.Marks GTAll.Endpoints
open scoped Topology
set_option autoImplicit false

theorem cubic_delta_limit {d δ : ℕ → ℝ} (growth : Tendsto d atTop atTop) {A c : ℝ}
    (cp : 0<c) (bound : ∀ᶠ n : ℕ in atTop,0≤δ n ∧ δ n≤A*(1+d n^2)*Real.exp (-c*d n)) :
    Tendsto δ atTop (𝓝 0) := by
  have grow : Tendsto (fun n => c*d n) atTop atTop := by
    apply tendsto_atTop.mpr; intro b
    filter_upwards [growth.eventually_ge_atTop (b/c)] with n hn
    exact (by nlinarith only [(div_le_iff₀ cp).mp hn])
  have exp := Real.tendsto_exp_neg_atTop_nhds_zero.comp grow
  have poly := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp grow
  have sum := (exp.const_mul A).add (poly.const_mul (A/c^2))
  apply squeeze_zero' (bound.mono (fun _ h => h.1)) (bound.mono (fun _ h => h.2))
  convert sum using 1
  · ext n
    simp only [Function.comp_apply]
    rw [show -c*d n= -(c*d n) by ring]; field_simp; ring
  · ring

theorem er_delta_eventually {d : ℕ → ℝ} {β : ℝ} (bp : 0<β) (b1 : β≤1)
    (growth : Tendsto d atTop atTop) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (rate : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) :
    Tendsto (fun n : ℕ => (binomLaw (Fin ⌊β*n⌋₊) (μ n)).real {j | j<3}) atTop (𝓝 0) := by
  apply cubic_delta_limit growth (A:=2) (c:=β/2) (half_pos bp)
  filter_upwards [rate,growth.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually_ge_atTop (6/β)]
    with n rate d1 n1 nb
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have t := er_fewer_three bp b1 d1 np (by nlinarith only [(div_le_iff₀ bp).mp nb]) (μ n) rate
  exact ⟨measureReal_nonneg,by simpa only [neg_mul] using t⟩

theorem endpoint_fraction_scale {n : ℝ} (np : 0<n) :
    n^(2/3:ℝ)/n=n^(-(1/3):ℝ) := by
  rw [show (-(1/3):ℝ)=2/3-1 by norm_num,Real.rpow_sub np,Real.rpow_one]

/-- The endpoint fraction is q3-o(1) even if q3 changes with n. -/
theorem cubic_endpoint_fraction {q δ : ℕ → ℝ} (prob : ∀ᶠ n : ℕ in atTop,q n∈Set.Icc 0 1)
    (nonneg : ∀ᶠ n in atTop,0≤δ n) (lim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => q n-(q n*(1-δ n)-(n:ℝ)^(-(1/3):ℝ))) atTop (𝓝 0) := by
  have first : Tendsto (fun n => q n*δ n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ lim
    · filter_upwards [prob,nonneg] with n q d; exact mul_nonneg q.1 d
    filter_upwards [prob,nonneg] with n q d; exact mul_le_of_le_one_left d q.2
  have second := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  convert first.add second using 1
  · ext n; simp only [Function.comp_apply]; ring
  · ring
end GTAll.CubicPassage
