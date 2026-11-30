import GTAll.OrdinarySecondMomentScale

namespace GTAll.Quenched

/-- The two deterministic count-conditioned main terms are close to 1/c and
1/c³ on a band for x=d(1-mp). The band radius b is explicit. -/
theorem normalized_component_centers {n d m c δ a b : ℝ} (np : 0<n) (dp : 0<d) (cp : 0<c)
    (ap : 0<a) (δp : 0<δ) (eq : δ=1-m*(d/n))
    (lb : a≤d*δ) (ub : d*δ≤2*c) (band : |d*δ-c|≤b) :
    |(m/δ)/n-1/c|≤2*c/(d*a)+b/(a*c) ∧
    |(m/δ^3)/(n*d^2)-1/c^3|≤2*c/(d*a^3)+7*c^2*b/(a^3*c^3) := by
  let x := d*δ
  have xp : 0<x := mul_pos dp δp
  have mx : m*d=n*(1-δ) := by rw [eq]; field_simp
  have id1 : (m/δ)/n=(1-δ)/x := by dsimp [x]; field_simp; linear_combination δ*mx
  have id3 : (m/δ^3)/(n*d^2)=(1-δ)/x^3 := by
    dsimp [x]; field_simp; linear_combination d^2*δ^3*mx
  have du : δ≤2*c/d := (le_div_iff₀' dp).mpr ub
  have gap (j : ℕ) : |(1-δ)/x^j-1/c^j|≤(2*c/d)/a^j+|x^j-c^j|/(a^j*c^j) := by
    have step := abs_sub_le ((1-δ)/x^j) (1/x^j) (1/c^j)
    have fst : |(1-δ)/x^j-1/x^j|=δ/x^j := by
      rw [←sub_div]; simp [abs_div,abs_of_pos δp,abs_of_pos (pow_pos xp _)]
    have snd : |1/x^j-1/c^j|=|x^j-c^j|/(x^j*c^j) := by
      rw [div_sub_div _ _ (pow_ne_zero _ xp.ne') (pow_ne_zero _ cp.ne'),one_mul,mul_one,abs_div,
        abs_sub_comm (c^j),abs_of_pos (mul_pos (pow_pos xp _) (pow_pos cp _))]
    rw [fst,snd] at step
    have powers := pow_le_pow_left₀ ap.le lb j
    exact step.trans (add_le_add (div_le_div₀ (δp.le.trans du) du (pow_pos ap _) powers)
      (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos (pow_pos ap _) (pow_pos cp _)) (mul_le_mul_of_nonneg_right powers (pow_nonneg cp.le _))))
  have first := gap 1
  simp only [pow_one] at first
  rw [id1,id3]
  constructor
  · apply first.trans
    rw [div_div]
    exact add_le_add_left (div_le_div_of_nonneg_right band (by positivity)) _
  · have fact : |x^3-c^3|≤7*c^2*b := by
      rw [show x^3-c^3=(x-c)*(x^2+x*c+c^2) by ring,abs_mul,abs_of_nonneg (by positivity : 0≤x^2+x*c+c^2)]
      have xx : x^2≤(2*c)^2 := pow_le_pow_left₀ xp.le ub 2
      have xc : x*c≤(2*c)*c := mul_le_mul_of_nonneg_right ub cp.le
      have pay : x^2+x*c+c^2≤7*c^2 := by nlinarith only [xx,xc]
      simpa only [mul_comm] using mul_le_mul band pay (by positivity) ((abs_nonneg _).trans band)
    apply (gap 3).trans
    rw [div_div]
    exact add_le_add_left (div_le_div_of_nonneg_right fact (by positivity)) _

end GTAll.Quenched
