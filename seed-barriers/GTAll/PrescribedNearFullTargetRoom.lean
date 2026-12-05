import GTAll.PrescribedProportionalDeficiency
namespace GTAll.Prescribed
open Filter Topology Real

/-- Eventually the exact rounded residual target exceeds every fixed
fraction κ<1, including when the allowance is nonintegral. -/
theorem near_full_target_room (η e : ℕ → ℝ) {κ : ℝ} (small : κ<1)
    (loss : Tendsto η atTop (𝓝 0)) (vanish : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,⌈κ*n⌉₊≤⌈(n:ℝ)-(n*η n+n*e n)⌉₊ ∧
      ⌈(n:ℝ)-(n*η n+n*e n)⌉₊=⌈(n:ℝ)-n*η n-n*e n⌉₊ := by
  have total := loss.add vanish
  rw [add_zero] at total
  filter_upwards [total.eventually (gt_mem_nhds (sub_pos.mpr small))] with n near
  have cap := mul_le_mul_of_nonneg_left near.le (Nat.cast_nonneg (α:=ℝ) n)
  exact ⟨Nat.ceil_mono (by linarith only [cap]),congrArg Nat.ceil (sub_add_eq_sub_sub ..)⟩
end GTAll.Prescribed
