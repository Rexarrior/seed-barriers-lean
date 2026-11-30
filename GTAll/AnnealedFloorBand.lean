import GTAll.LateMargins
import GTAll.DeadlineStationaryCurve

namespace GTAll.ERCenter

/-- Including the floored left endpoint costs at most one service. Choosing
half of the displayed cutoff constant in the lower-drift estimate absorbs
that service uniformly, even at the first included rank. -/
theorem late_floor_band {n d L : ℝ} (d1 : 1≤d) (n5 : d^5≤n) (L1 : 1≤L) (t : ℕ)
    (rank : ⌊(2*L)*n/d^3⌋₊≤t) : L/d^3≤(t:ℝ)/n ∧ 1≤d^3*((t:ℝ)/n) := by
  have dp := zero_lt_one.trans_le d1
  have np := (pow_pos dp 5).trans_le n5
  have d3 : d^3≤n := (pow_le_pow_right₀ d1 (by decide : 3≤5)).trans n5
  have base : 1≤L*n/d^3 := (one_le_div (pow_pos dp 3)).mpr
    (d3.trans (le_mul_of_one_le_left np.le L1))
  have rounded := Nat.lt_floor_add_one ((2*L)*n/d^3)
  have bound : L*n/d^3≤(t:ℝ) := by
    have rt : (⌊(2*L)*n/d^3⌋₊:ℝ)≤t := by exact_mod_cast rank
    linarith only [rounded,rt,base,show (2*L)*n/d^3=2*(L*n/d^3) by ring]
  have lower : L/d^3≤(t:ℝ)/n := (le_div_iff₀ np).mpr ((by ring : L/d^3*n=L*n/d^3).le.trans bound)
  exact ⟨lower,L1.trans (((div_le_iff₀ (pow_pos dp 3)).mp lower).trans_eq (mul_comm ..))⟩

end GTAll.ERCenter
