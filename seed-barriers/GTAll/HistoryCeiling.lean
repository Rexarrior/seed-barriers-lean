import GTAll.PhysicalHistoryFamily

namespace GTAll.Enumeration
open Filter Asymptotics GTAll.Clocks
open scoped Topology
set_option autoImplicit false

/-- The manuscript ceiling satisfies the time budget exactly. All small-cap
    hypotheses follow eventually from its stated asymptotic conditions. -/
theorem ceiling_regime (k : ℕ → ℕ) (d h : ℕ → ℝ) (m : ℕ → ℕ)
    (size : ∀ᶠ n in atTop,(endCount (k n):ℝ)=n*d n)
    (ceiling : ∀ᶠ n in atTop,m n=⌈4*(endCount (k n):ℝ)*h n⌉₊)
    (growth : Tendsto d atTop atTop) (late : Tendsto m atTop atTop)
    (small : Tendsto (fun n => (m n:ℝ)*d n/(n:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,1≤d n ∧ 0<n ∧ 0<m n ∧ 4*m n≤endCount (k n) ∧
      4*(endCount (k n):ℝ)*h n≤(m n:ℝ) := by
  filter_upwards [size,ceiling,history_limits growth small,late.eventually (eventually_ge_atTop 1)] with n mass ceil reg mp
  obtain ⟨d1,np,room⟩ := reg
  rw [←mass] at room
  refine ⟨d1,np,by omega,by exact_mod_cast room,?_⟩
  rw [ceil]; exact Nat.le_ceil _

/-- Uniform finite physical-event estimates imply exactly the stated
    asymptotic order including the exponentially small time-overflow term. -/
theorem horizon_bigO {m : ℕ → ℕ} {d δ : ℕ → ℝ} {c : ℝ} (growth : Tendsto d atTop atTop)
    (nonneg : ∀ᶠ n in atTop,0≤δ n)
    (bound : ∀ᶠ n in atTop,δ n≤24*(m n:ℝ)*d n/(n:ℝ)+Real.exp (-c*m n)) :
    δ=O[atTop](fun n => (m n:ℝ)*d n/(n:ℝ)+d n^3/n+Real.exp (-c*m n)) := by
  apply IsBigO.of_bound 24
  filter_upwards [nonneg,bound,growth.eventually (eventually_ge_atTop (1:ℝ))] with n pos b d1
  have d0 : 0≤d n := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg pos,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  nlinarith only [b,show 0≤d n^3/(n:ℝ) by positivity,Real.exp_pos (-c*m n),
    show 24*(m n:ℝ)*d n/(n:ℝ)=24*((m n:ℝ)*d n/n) by ring]
end GTAll.Enumeration
