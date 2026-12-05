import GTAll.DeadlineUniformRanks
import GTAll.OriginalInverseClockFactor
namespace GTAll.Service
open Real

/-- Flooring the true retained anchor and the lower deadline rank costs
one service. Once K dominates log² n this cost fits the same strip bound. -/
theorem original_floor_strip_width {F J H ℓ : ℝ} {K : ℕ} (fn : 0≤F) (jp : 0≤J+1)
    (lp : 0<ℓ) (hk : H≤K) (scale : ℓ^2≤K) :
    let a := ⌊F⌋₊
    let l := ⌊F-(J+1)*(H/ℓ^2)⌋₊
    0≤H → l≤a ∧ ((a-l:ℕ):ℝ)≤((J+2)/ℓ^2)*K := by
  intro a l hn
  have sub : l≤a := Nat.floor_mono (sub_le_self _ (mul_nonneg jp (div_nonneg hn (sq_nonneg ℓ))))
  refine ⟨sub,?_⟩
  rw [Nat.cast_sub sub]
  have lo := Nat.lt_floor_add_one (F-(J+1)*(H/ℓ^2))
  have hi := Nat.floor_le fn
  change F-(J+1)*(H/ℓ^2)<(l:ℝ)+1 at lo
  change (a:ℝ)≤F at hi
  have wid : (a:ℝ)-l≤(J+1)*(H/ℓ^2)+1 := by linarith only [lo,hi]
  have pp := sq_pos_of_pos lp
  apply wid.trans
  have small : 1≤(K:ℝ)/ℓ^2 := (one_le_div pp).mpr scale
  calc _ ≤ (J+1)*((K:ℝ)/ℓ^2)+(K:ℝ)/ℓ^2 :=
        add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk pp.le) jp) small
       _ = _ := by ring

/-- The same rounded K as in the original clock theorem gives the
endpoint small parameter with the actual logarithmic rate. -/
theorem original_cap_times_probability {n d q qmin K₀ C ℓ : ℝ}
    (np : 0<n) (dp : 0<d) (qp : 0<qmin) (ql : qmin≤q) (kn : 0≤K₀) (cn : 0≤C) (ln : 0≤ℓ)
    (sparse : d^4≤n) :
    let K := ⌈K₀*n/(q*d^4)⌉₊
    (K:ℝ)*(d/n)*(C*d^2*ℓ)≤((K₀/qmin+1)*C)*(ℓ/d) := by
  intro K
  have qpos := qp.trans_le ql
  have d4 := pow_pos dp 4
  have x0 : 0≤K₀*n/(q*d^4) := by positivity
  have bound : (K:ℝ)≤(K₀/qmin+1)*(n/d^4) := by
    apply (Nat.ceil_lt_add_one x0).le.trans
    have first : K₀*n/(q*d^4)≤(K₀/qmin)*(n/d^4) := by
      calc _ ≤ K₀*n/(qmin*d^4) := div_le_div_of_nonneg_left (mul_nonneg kn np.le) (mul_pos qp d4)
                                    (mul_le_mul_of_nonneg_right ql d4.le)
           _ = _ := by ring
    have last := (one_le_div d4).mpr sparse
    calc _ ≤ (K₀/qmin)*(n/d^4)+n/d^4 := add_le_add first last
         _ = _ := by ring
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound (div_nonneg dp.le np.le)) (by positivity : 0≤C*d^2*ℓ)).trans_eq
  field_simp [np.ne',dp.ne',qp.ne']; ring
end GTAll.Service
