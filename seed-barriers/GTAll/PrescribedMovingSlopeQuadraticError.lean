import GTAll.PrescribedPhysicalQuadraticCoordinates
namespace GTAll.Prescribed
open Real Set GTAll.ClockMargins GTAll.Clocks

/-- Finite uniform deterministic error on the compact physical clock,
including the prelimit signed slope and the prelimit seed coordinate.
The sign and convergence of the slope play no role. -/
theorem moving_slope_quadratic_error {n d K b M R α X H s : ℝ}
    (np : 0<n) (dp : 0<d) (kp : 0<K) (mp : 0≤M) (F : ℝ → ℝ)
    (sm : ContDiff ℝ 3 F) (zero : F 0=0) (one : deriv F 0=1-b)
    (two : iteratedDeriv 2 F 0=K) (third : ∀ z∈Icc 0 1,|iteratedDeriv 3 F z|≤M) (ss : s∈Icc 0 R) :
    let a := brownianSeedUnit n K
    let u := brownianClockUnit n K
    let z := hitProb (s*u)
    let e := M/K*u*R^3/2
    let T := H*R+R^2/2+1
    let δ := R*u+(a/n)*T
    |b*a|≤H → |α/a|≤X → e≤1 → δ≤1 →
    |n*d*(1-z)*GTAll.drift F (α/n) z/(d*a)-(α/a-(b*a)*s+s^2/2)|≤
        e+(H+R)*(u*R^2)+X*δ+(R*u)*(2*X+T) := by
  intro a u z e T δ signed budget costly small
  have units := brownian_units np kp
  have ap : 0<a := units.1
  have up : 0<u := units.2.1
  have Hn := (abs_nonneg _).trans signed
  have Xn := (abs_nonneg _).trans budget
  have sn := ss.1
  have rn := ss.1.trans ss.2
  have subBound (x y : ℝ) : |x-y|≤|x|+|y| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)
  have xy := compact_time_coordinate up ss
  let y := z/u
  have yn : 0≤y := div_nonneg xy.1 up.le
  have ys : y≤s := (div_le_iff₀ up).mpr xy.2.1
  have yz := ys.trans ss.2
  have zr : z≤R*u := xy.2.1.trans (mul_le_mul_of_nonneg_right ss.2 up.le)
  let Q := n/a*(F z-z)
  let m (t : ℝ) := -(b*a)*t+t^2/2
  have paid : |Q-m y|≤e := physical_quadratic_remainder np kp mp F sm zero one two third ss
  have mq : |m y|≤H*R+R^2/2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_neg,abs_of_nonneg yn,abs_of_nonneg (by positivity : 0≤y^2/2)]
    exact add_le_add (mul_le_mul signed yz yn Hn) (div_le_div_of_nonneg_right (pow_le_pow_left₀ yn yz 2) (by norm_num))
  have qb : |Q|≤T := by
    have triangle := abs_add_le (Q-m y) (m y)
    rw [sub_add_cancel] at triangle
    dsimp only [T]; linarith only [triangle,paid,costly,mq]
  have dt : m y-m s=(y-s)*(-(b*a)+(y+s)/2) := by dsimp [m]; ring
  have bound : |m y-m s|≤(H+R)*(u*R^2) := by
    rw [dt,abs_mul,mul_comm (H+R)]
    apply mul_le_mul xy.2.2 _ (abs_nonneg _) (by positivity)
    apply (abs_add_le _ _).trans
    rw [abs_neg,abs_of_nonneg (by positivity : 0≤(y+s)/2)]
    linarith only [signed,yz,ss.2]
  have fid : F z=z+(a/n)*Q := by dsimp [Q]; field_simp [np.ne',ap.ne']; ring
  have fb : |F z|≤δ := by
    conv_lhs => rw [fid]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg xy.1,abs_mul,abs_of_nonneg (div_pos ap np).le]
    exact add_le_add zr (mul_le_mul_of_nonneg_left qb (div_pos ap np).le)
  let X₀ := α/a
  let V := X₀+Q-X₀*F z
  have bx : |X₀*F z|≤X*δ := by
    rw [abs_mul]; exact mul_le_mul budget fb (abs_nonneg _) Xn
  have vx : |V|≤2*X+T := by
    have bx' : |X₀*F z|≤X := by
      apply bx.trans
      simpa only [mul_one] using mul_le_mul_of_nonneg_left small Xn
    have sub := subBound (X₀+Q) (X₀*F z)
    change |X₀+Q-X₀*F z|≤2*X+T
    linarith only [sub,abs_add_le X₀ Q,budget,qb,bx']
  have vz : |z*V|≤(R*u)*(2*X+T) := by
    rw [abs_mul,abs_of_nonneg xy.1]
    exact mul_le_mul zr vx (abs_nonneg _) (mul_nonneg rn up.le)
  have id : n*d*(1-z)*GTAll.drift F (α/n) z/(d*a)-(α/a-(b*a)*s+s^2/2)=
      (Q-m y)+(m y-m s)-(X₀*F z)-(z*V) := by
    dsimp only [Q,m,X₀,V,GTAll.drift]
    field_simp [np.ne',dp.ne',ap.ne']; ring
  rw [id]
  exact (subBound _ _).trans (add_le_add ((subBound _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add paid bound)) bx)) vz)
end GTAll.Prescribed
