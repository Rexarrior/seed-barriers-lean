import GTAll.RetainedLocationPayment
import GTAll.DeadlineEnvelopeConstants

namespace GTAll.Quenched

/-- The minimizing rank is unique on the whole closed window, including ranks
to the right of the stationary zero. The exact quartic factorization applies
on both sides. -/
theorem retained_center_rank_unique {L M s γ t H k F G d lo : ℝ}
    (Mp : 0<M) (tp : 0≤t) (dp : 0<d) (lop : 0<lo)
    (a : RetainedCenter L M s γ t H k F) (b : RetainedCenter L M s γ t H k G)
    (slope : lo*d≤s-t*H) (small : t*retainedMass s (γ*k) t F≤(lo*d)^2/2)
    (stat : M*retainedMass s (γ*k) t F*(s-t*F)=1) : F=G := by
  have fH := a.2.1.2
  have gH := b.2.1.2
  have slopes : lo*d≤s-t*F+t*(F-G)/2 := by
    have cut := mul_nonneg tp (show 0≤2*H-(F+G) by linarith only [fH,gH])
    linarith only [slope,cut]
  have sq := pow_le_pow_left₀ (mul_pos lop dp).le slopes 2
  have price : 0<(s-t*F+t*(F-G)/2)^2-retainedMass s (γ*k) t F*t := by
    linarith only [sq,small,sq_pos_of_pos (mul_pos lop dp)]
  have eq := stationary_queue_identity a.2.2.1 stat (F-G)
  rw [show F-(F-G)=G by ring,b.2.2.1] at eq
  by_contra ne
  have gt := mul_pos (mul_pos (half_pos Mp) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))) price
  linarith only [eq,gt]

end GTAll.Quenched
