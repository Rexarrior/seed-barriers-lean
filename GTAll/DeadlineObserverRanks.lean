import GTAll.DeadlineCenteredClocks
import GTAll.DeadlineUniformGrowth

namespace GTAll.Service
open GTAll.Quenched

/-- The deterministic cutoff R₀, original K, and rounded upper rank all fit
at once. The lower rank is strictly positive and the upper rank is at most
the floor of the stationary rank, as in the unnumbered assertion of §6. -/
theorem deadline_observer_ranks {n : ℕ} {d q B K₀ C J F L ℓ : ℝ}
    (np : 0<(n:ℝ)) (dp : 0<d) (qp : 0<q) (q1 : q≤1) (Bp : 0<B) (lp : 0<L) (Cp : 0≤C)
    (largeK : B<K₀) (lpos : 0<ℓ) (jp : 3≤J) (wide : 2≤(B*n/d^4)/ℓ^2)
    (loc : (B*n/d^4)/L≤F) (top : F≤B*n/d^4) (room : (J+2)*L≤ℓ^2)
    (inside : B*n/d^4≤n) (mass : 1≤(n:ℝ)/d^3) (ceilRoom : C*n/d^3+1≤n) :
    let H := B*n/d^4
    let Δ := H/ℓ^2
    let l := ⌊F-(J+1)*Δ⌋₊
    let b := ⌊F-J*Δ⌋₊
    let u := ⌈F-(J-1)*Δ⌉₊
    let R := ⌈C*n/d^3⌉₊
    let K := ⌈K₀*n/(q*d^4)⌉₊
    0≤F-(J+1)*Δ ∧ 0<l ∧ l<b ∧ b<u ∧ u≤⌊F⌋₊ ∧ u<K ∧ u≤n ∧ R≤n ∧
      C*n/d^3≤(R:ℝ) ∧ (R:ℝ)≤(C+1)*((n:ℝ)/d^3) := by
  let H := B*n/d^4
  let Δ := H/ℓ^2
  let l := ⌊F-(J+1)*Δ⌋₊
  let b := ⌊F-J*Δ⌋₊
  let u := ⌈F-(J-1)*Δ⌉₊
  let R := ⌈C*n/d^3⌉₊
  let K := ⌈K₀*n/(q*d^4)⌉₊
  have Hp : 0<H := by dsimp [H]; positivity
  have dx : 0<Δ := div_pos Hp (sq_pos_of_pos lpos)
  have space : (J+2)*Δ≤F := by
    apply le_trans _ loc
    rw [le_div_iff₀ lp]
    have z := mul_le_mul_of_nonneg_right room dx.le
    convert z using 1 <;> dsimp only [Δ,H] <;> field_simp <;> ring
  have gap : 2≤F-(J+1)*Δ := by change 2≤Δ at wide; linarith only [space,wide]
  have non : 0≤F-(J+1)*Δ := by linarith only [gap]
  have first : 0<l := Nat.floor_pos.mpr (by linarith only [gap])
  obtain ⟨lb,bu,far,_,_,_⟩ := rounded_deadline_rank_geometry wide jp non
  have uf : (u:ℝ)<F := by change Δ≤F-(u:ℝ) at far; linarith only [far,dx]
  have KK : H<(K:ℝ) := by
    have lb' : H<K₀*n/d^4 := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right largeK np) (pow_pos dp 4)
    have big := div_le_div_of_nonneg_left (mul_nonneg (Bp.trans largeK).le np.le) (mul_pos qp (pow_pos dp 4))
      (mul_le_of_le_one_left (pow_pos dp 4).le q1)
    exact lb'.trans_le (big.trans (Nat.le_ceil _))
  have rp : 0≤C*n/d^3 := by positivity
  have ceil : (R:ℝ)<C*n/d^3+1 := Nat.ceil_lt_add_one rp
  have Rn : R≤n := by exact_mod_cast (ceil.le.trans ceilRoom)
  refine ⟨non,first,lb,bu,Nat.le_floor uf.le,?_,?_,Rn,Nat.le_ceil _,?_⟩
  · exact_mod_cast (uf.trans_le top |>.trans KK)
  · exact_mod_cast (uf.le.trans (top.trans inside))
  · apply ceil.le.trans
    linarith only [mass,show C*n/d^3=C*((n:ℝ)/d^3) by ring]

end GTAll.Service
