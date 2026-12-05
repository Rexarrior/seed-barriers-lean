import GTAll.DeadlineRoundedRanks

namespace GTAll.Service
open Finset GTAll.Quenched

/-- Both nominal brackets for the exact floor/ceil observer ranks, with
explicit minimum, squared clock weights and the two margins from τ. -/
theorem rounded_nominal_windows (ψ : ℕ → ℝ) {F J Δ H c C : ℝ} (large : 2≤Δ)
    (Jp : 3≤J) (room : 0≤F-(J+1)*Δ) (Hp : 0<H) (cp : 0<c) (Cp : 0<C)
    (bounds : ∀ i : ℕ,(i:ℝ)<F → c*(F-i)^2/H≤ψ i ∧ ψ i≤C*(F-i)^2/H) :
    let l := ⌊F-(J+1)*Δ⌋₊
    let b := ⌊F-J*Δ⌋₊
    let u := ⌈F-(J-1)*Δ⌉₊
    let z := H/(2*C*(J+2)^2*Δ)
    let τ := prefixSum u b (fun i => (ψ i)⁻¹)
    (∀ i≤u,c*Δ^2/H≤ψ i) ∧ prefixSum u u (fun i => ((ψ i)⁻¹)^2)≤(H/c)^2/(3*Δ^3) ∧
      prefixSum u l (fun i => (ψ i)⁻¹)+z≤τ ∧ τ+z≤prefixSum u u (fun i => (ψ i)⁻¹) := by
  let l := ⌊F-(J+1)*Δ⌋₊
  let b := ⌊F-J*Δ⌋₊
  let u := ⌈F-(J-1)*Δ⌉₊
  let z := H/(2*C*(J+2)^2*Δ)
  have dp : 0<Δ := by linarith
  have jp : 0<J+2 := by linarith
  obtain ⟨lb,bu,far,near,len₁,len₂⟩ := rounded_deadline_rank_geometry large Jp room
  have lower (i : ℕ) (iu : i≤u) : (i:ℝ)<F := by
    have le : (i:ℝ)≤u := by exact_mod_cast iu
    linarith
  have qlo (i : ℕ) (hu : i≤u) : 0<ψ i := by
    have g := lower i hu
    exact (div_pos (mul_pos cp (pow_pos (sub_pos.mpr g) _)) Hp).trans_le (bounds i g).1
  have h := deadline_nominal_budgets ψ u (lower u le_rfl) Hp cp (fun i iu => (bounds i (lower i iu)).1)
  have block (j k : ℕ) (lj : l≤j) (jk : j≤k) (ku : k≤u) (len : Δ/2≤((k-j:ℕ):ℝ)) :
      z≤prefixSum u k (fun i => (ψ i)⁻¹)-prefixSum u j (fun i => (ψ i)⁻¹) := by
    have bound := deadline_nominal_margin ψ j k (lower k ku) Hp Cp
      (fun i hi => qlo i ((mem_Ico.mp hi).2.le.trans ku))
      (fun i hi => (bounds i (lower i ((mem_Ico.mp hi).2.le.trans ku))).2)
    rw [deadline_prefix_eq_range _ _ ku,deadline_prefix_eq_range _ _ (jk.trans ku),←sum_Ico_eq_sub _ jk]
    apply le_trans _ bound
    have jf := lower j (jk.trans ku)
    have dist : F-(j:ℝ)≤(J+2)*Δ := by
      have s : (l:ℝ)≤j := by exact_mod_cast lj
      linarith
    have top := mul_le_mul_of_nonneg_right len Hp.le
    have den := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_pos.mpr jf).le dist 2) Cp.le
    calc
      z = (Δ/2*H)/(C*((J+2)*Δ)^2) := by dsimp [z]; field_simp; ring
      _ ≤ _ := div_le_div₀ (by positivity) top (mul_pos Cp (pow_pos (sub_pos.mpr jf) _)) den
  have margin₁ := block l b le_rfl lb.le bu.le len₁
  have margin₂ := block b u lb.le bu.le le_rfl len₂
  refine ⟨fun i iu => ?_,?_,by linarith only [margin₁],by linarith only [margin₂]⟩
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le far 2) cp.le) Hp.le).trans (h.1 i iu)
  · rw [deadline_prefix_eq_range _ _ le_rfl]
    exact h.2.2.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le far 3) (by norm_num)))

end GTAll.Service
