import GTAll.PrescribedBrownianFullBridge

namespace GTAll.Prescribed
open Filter Topology Real

/-- Removing an integer compact horizon when the mass lost between the
two stopping tests is bounded by C/R. The constant is chosen before R. -/
theorem terminal_limit_from_compact_stops (terminal : ℕ → ℝ) (compact : ℕ → ℕ → ℝ)
    (limit : ℕ → ℝ) (p C L : ℝ) (_cn : 0≤C)
    (converges : ∀ R : ℕ,0<R → Tendsto (compact R) atTop (𝓝 (limit R)))
    (limitConverges : Tendsto limit atTop (𝓝 p))
    (transfer : ∀ R : ℕ,L≤(R:ℝ) → ∀ δ>0,∀ᶠ n in atTop,
      |terminal n-compact R n|≤C/R+δ) :
    Tendsto terminal atTop (𝓝 p) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have quarter : 0<ε/4 := by positivity
  obtain ⟨N,hn⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp limitConverges) (ε/4) quarter)
  obtain ⟨R,rlarge⟩ := exists_nat_gt (max (max 1 L) (max N (4*C/ε)))
  have rpos : 0<(R:ℝ) := zero_lt_one.trans ((le_max_left (1:ℝ) L).trans_lt ((le_max_left _ _).trans_lt rlarge))
  have natpos : 0<R := by exact_mod_cast rpos
  have rn : N≤R := by
    exact_mod_cast ((le_max_left (N:ℝ) (4*C/ε)).trans ((le_max_right _ _).trans rlarge.le))
  have rl := (le_max_right (1:ℝ) L).trans ((le_max_left _ _).trans rlarge.le)
  have rc := (le_max_right (N:ℝ) (4*C/ε)).trans_lt ((le_max_right _ _).trans_lt rlarge)
  have price : C/(R:ℝ)<ε/4 := (div_lt_iff₀ rpos).mpr (by linarith only [(div_lt_iff₀ ep).mp rc])
  have outer := hn R rn
  rw [Real.dist_eq] at outer
  filter_upwards [Metric.tendsto_nhds.mp (converges R natpos) (ε/4) quarter,transfer R rl (ε/4) quarter]
    with n finite close
  rw [Real.dist_eq] at finite ⊢
  linarith only [abs_sub_le (terminal n) (compact R n) p,abs_sub_le (compact R n) (limit R) p,
    finite,close,price,outer]
end GTAll.Prescribed
