import GTAll.DeadlineRoundedClocks

namespace GTAll.Service
open Finset GTAll.Quenched

/-- All three estimates in eq:qc-clockscales for the exact floor/ceiling
ranks and the actual minimum over every integer through h_u. The constants
are explicit in the two curvature bounds and the fixed J. -/
theorem printed_clock_scales {H F J ℓ c C : ℝ} (ψ : ℕ → ℝ) (Hp : 0<H) (lp : 0<ℓ)
    (cp : 0<c) (Cp : 0<C) (Jp : 3≤J) (wide : 2≤H/ℓ^2) (room : 0≤F-(J+1)*(H/ℓ^2))
    (curve : ∀ i : ℕ,(i:ℝ)<F → c*(F-i)^2/H≤ψ i ∧ ψ i≤C*(F-i)^2/H) :
    let Δ := H/ℓ^2
    let b := ⌊F-J*Δ⌋₊
    let u := ⌈F-(J-1)*Δ⌉₊
    let τ := ∑ i∈range b,(ψ i)⁻¹
    let m := (range (u+1)).inf' ⟨u,mem_range.mpr (Nat.lt_succ_self u)⟩ ψ
    ℓ^2/(2*C*(J+2)^2)≤τ ∧ τ≤ℓ^2/c ∧
      c*H/ℓ^4≤m ∧ m≤C*(J+2)^2*H/ℓ^4 ∧
      (∑ i∈range u,((ψ i)⁻¹)^2)≤ℓ^6/(3*c^2*H) := by
  let Δ := H/ℓ^2
  let l := ⌊F-(J+1)*Δ⌋₊
  let b := ⌊F-J*Δ⌋₊
  let u := ⌈F-(J-1)*Δ⌉₊
  have dx : 0<Δ := div_pos Hp (sq_pos_of_pos lp)
  have jp : 0<J+2 := by linarith
  obtain ⟨lb,bu,far,near,_,_⟩ := rounded_deadline_rank_geometry wide Jp room
  change Δ≤F-(u:ℝ) at far
  change F-(l:ℝ)≤(J+2)*Δ at near
  have uf : (u:ℝ)<F := by linarith only [far,dx]
  have before (i : ℕ) (iu : i≤u) : (i:ℝ)<F := (by exact_mod_cast iu : (i:ℝ)≤u).trans_lt uf
  have z := rounded_nominal_windows ψ wide Jp room Hp cp Cp curve
  obtain ⟨minimum,squares,left,_⟩ := z
  rw [deadline_prefix_eq_range _ _ (lb.le.trans bu.le),deadline_prefix_eq_range _ _ bu.le] at left
  rw [deadline_prefix_eq_range _ _ le_rfl] at squares
  have seed : 0≤∑ i∈range l,(ψ i)⁻¹ := by
    apply sum_nonneg
    intro i hi
    apply inv_nonneg.mpr
    exact (by positivity : 0≤c*Δ^2/H).trans (minimum i (((mem_range.mp hi).trans lb).trans bu).le)
  have top := (deadline_nominal_budgets ψ b (before b bu.le) Hp cp (fun i hi => (curve i (before i (hi.trans bu.le))).1)).2.1
  have bd : Δ≤F-(b:ℝ) := far.trans (sub_le_sub_left (by exact_mod_cast bu.le : (b:ℝ)≤u) F)
  have ud : F-(u:ℝ)≤(J+2)*Δ := (sub_le_sub_left (by exact_mod_cast (lb.trans bu).le : (l:ℝ)≤u) F).trans near
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply le_trans _ ((le_add_of_nonneg_left seed).trans left)
    exact le_of_eq (by field_simp; ring)
  · apply top.trans
    apply (div_le_div_of_nonneg_left (div_pos Hp cp).le dx bd).trans_eq
    simp only [Δ]; field_simp; ring
  · apply Finset.le_inf'
    intro i hi
    apply le_trans _ (minimum i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    exact le_of_eq (by field_simp; ring)
  · apply (Finset.inf'_le ψ (mem_range.mpr (Nat.lt_succ_self u))).trans ((curve u uf).2.trans ?_)
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_pos.mpr uf).le ud 2) Cp.le) Hp.le).trans_eq
    simp only [Δ]; field_simp; ring
  · apply squares.trans_eq
    field_simp; ring

end GTAll.Service
