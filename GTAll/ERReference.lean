import GTAll.ERHeightComparison

namespace GTAll.ERCenter

open Set Filter GTAll.Rows

theorem grid_probability_location {c q L d n : ℝ} {g : ℕ → ℝ}
    (law : ThresholdLaw c q d g) (hc : 0<c) (hL : 0<L)
    (geom : GridGeometry c q L d n g) (t : ℕ) (ht : t≤cutoff L n d) :
    |bin (d/n) t g-(t:ℝ)/n|≤(4*L^2+c*L)/d^4+L/(n*d) := by
  have nn := geom.pop
  have dp : 0<d := by linarith [geom.dn]
  let y := (t:ℝ)/n
  let x := d*y
  have yp : 0≤y := div_nonneg (Nat.cast_nonneg _) nn.le
  have xp : 0≤x := mul_nonneg dp.le yp
  have zone : y≤L/d^3 := geom.zone t ht
  have xb : x≤L/d^2 := by
    convert mul_le_mul_of_nonneg_left zone dp.le using 1; field_simp; ring
  have hg (j : ℕ) : |g j|≤1 := by rw [abs_of_nonneg (law.support j).1]; exact (law.support j).2
  have tay := response_taylor hg 1 xp
  norm_num [Finset.sum_range_succ,delta,law.zero] at tay
  have e : g 1 * x = (1-c/d)*y := by rw [law.first]; dsimp [x]; field_simp; ring
  have fx : |response g x-(1-c/d)*y|≤4*x^2 := by
    rw [← e,mul_comm (g 1) x]; exact tay
  have tilt : |(1-c/d)*y-y|≤c*L/d^4 := by
    rw [show (1-c/d)*y-y= -(c/d*y) by ring,abs_neg,abs_of_nonneg (mul_nonneg (div_nonneg hc.le dp.le) yp)]
    convert mul_le_mul_of_nonneg_left zone (div_nonneg hc.le dp.le) using 1; field_simp; ring
  have sq := pow_le_pow_left₀ xp xb 2
  have square : 4*x^2 ≤ 4*L^2/d^4 := by convert mul_le_mul_of_nonneg_left sq (by norm_num : (0:ℝ)≤4) using 1; ring
  have diff := (grid_response_bound law geom t ht).2.2
  let Q := bin (d/n) t g
  change |Q-response g x|≤_ at diff
  change |Q-y|≤_
  exact (abs_sub_le Q (response g x) y).trans (by
    have fy := (abs_sub_le (response g x) ((1-c/d)*y) y).trans (add_le_add (fx.trans square) tilt)
    linarith only [diff,fy,show (4*L^2+c*L)/d^4=4*L^2/d^4+c*L/d^4 by ring])

/-- The rounded count in the manuscript's variance formula, in units of vertices. -/
noncomputable def roundedSeeds (B : ℝ) : ℕ := ⌊B+1/2⌋₊

theorem reference_approximation {c q L d n : ℝ} {g : ℕ → ℝ}
    (law : ThresholdLaw c q d g) (hc : 0<c) (hq : 0<q) (hL : 0<L)
    (geom : GridGeometry c q L d n g) (small : 2*L/d^2≤1/2)
    (t : ℕ) (ht : t≤cutoff L n d) (positive : 0≤height n (d/n) g t)
    (loc : |(t:ℝ)/n-c/(s g*d^3)| ≤ (24*L^2/q)/d^5+2/n) :
    let Q := bin (d/n) t g
    let a : ℝ := roundedSeeds (height n (d/n) g t)
    let z₀ := c/(s g*d^3)
    |((n-a)*Q/(1-Q))/(n*z₀)-1|≤
      (4/c*(4*L^2+c*L+24*L^2/q+L+2)+6*L+2)*(1/d+d^3/n) := by
  let B := height n (d/n) g t
  let a : ℝ := roundedSeeds B
  let Q := bin (d/n) t g
  let y := (t:ℝ)/n
  let z₀ := c/(s g*d^3)
  let h := 1/d+d^3/n
  let A := 4*L^2+c*L+24*L^2/q
  let K := 2/c*(A+L+2)
  have nn := geom.pop
  have d1 := geom.dn
  have dp : 0<d := by linarith
  have sp : 0<s g := (half_pos hq).trans_le geom.curv
  have s2 : s g≤2 := by dsimp [s,delta]; rw [law.zero]; linarith [(law.support 1).1,(law.support 2).2]
  have zp : 0<z₀ := div_pos hc (mul_pos sp (pow_pos dp 3))
  have posA : 0<A := by dsimp [A]; positivity
  have ti : (t:ℝ)≤n := (show (t:ℝ)≤cutoff L n d by exact_mod_cast ht).trans geom.interior.le
  have ps := grid_response_bound law geom t ht
  have Q0 : 0≤Q := ps.1
  have Qh : Q≤1/2 := ps.2.1.trans small
  have den : 0<1-Q := by linarith
  have B_le : B≤t := by
    change ((t:ℝ)-n*Q)/(1-Q)≤t
    apply (div_le_iff₀ den).mpr; nlinarith only [mul_le_mul_of_nonneg_right ti Q0]
  have al : 0≤a := Nat.cast_nonneg _
  have au : a≤(t:ℝ)+1 := by
    have af : a≤B+1/2 := Nat.floor_le (by dsimp [B]; linarith)
    linarith only [af,B_le]
  have aScaled : a/n≤L/d^3+1/n := by
    have b := div_le_div_of_nonneg_right au nn.le
    rw [add_div] at b; linarith only [b,geom.zone t ht]
  have d3 : 1≤d^3 := one_le_pow₀ d1
  have h1 : 1/d≤h := le_add_of_nonneg_right (div_nonneg (pow_nonneg dp.le 3) nn.le)
  have h2 : d^3/n≤h := le_add_of_nonneg_left (one_div_nonneg.mpr dp.le)
  have h3 : 1/n≤h := (div_le_div_of_nonneg_right d3 nn.le).trans h2
  have step {j k : ℕ} (le : j≤k) (b : ℝ) (hb : 0≤b) : b/d^k≤b/d^j :=
    div_le_div_of_nonneg_left hb (pow_pos dp j) (pow_le_pow_right₀ d1 le)
  have aq : Q+a/n≤(3*L+1)*h := by
    have qa := ps.2.1.trans (step (j:=1) (k:=2) (by decide) (2*L) (by positivity))
    have aa := step (j:=1) (k:=3) (by decide) L hL.le
    simp only [pow_one] at qa aa
    have ea := mul_le_mul_of_nonneg_left h1 (by positivity : 0≤3*L)
    change Q≤_ at qa
    linarith only [aScaled,qa,aa,h3,ea,show 3*L*(1/d)=2*L/d+L/d by ring]
  have dz := (abs_sub_le Q y z₀).trans (add_le_add (grid_probability_location law hc hL geom t ht) loc)
  have e5 := step (j:=4) (k:=5) (by decide) (24*L^2/q) (by positivity)
  have ed : L/(n*d)≤L/n := div_le_div_of_nonneg_left hL.le nn (le_mul_of_one_le_right nn.le d1)
  have Qz : |Q-z₀|≤A/d^4+(L+2)/n := by
    apply dz.trans
    dsimp [A]; linarith only [e5,ed,show (L+2)/n=L/n+2/n by ring,
      show (4*L^2+c*L+24*L^2/q)/d^4=(4*L^2+c*L)/d^4+(24*L^2/q)/d^4 by ring]
  have rel : |Q/z₀-1|≤K*h := by
    rw [show Q/z₀-1=(Q-z₀)/z₀ by field_simp,abs_div,abs_of_pos zp]
    have eq : (A/d^4+(L+2)/n)/z₀=(s g/c)*(A*(1/d)+(L+2)*(d^3/n)) := by
      dsimp [z₀]; field_simp; ring
    apply (div_le_div_of_nonneg_right Qz zp.le).trans
    rw [eq]
    have first := div_le_div_of_nonneg_right s2 hc.le
    have second : A*(1/d)+(L+2)*(d^3/n)≤(A+L+2)*h := by
      linarith only [mul_le_mul_of_nonneg_left h1 posA.le,mul_le_mul_of_nonneg_left h2 (by positivity : 0≤L+2)]
    have pos : 0≤A*(1/d)+(L+2)*(d^3/n) := by positivity
    dsimp [K]
    simpa only [mul_assoc] using mul_le_mul first second pos (by positivity : 0≤2/c)
  let W := (1-a/n)/(1-Q)
  have diff : |W-1|≤2*(Q+a/n) := by
    have iden : W-1=(Q-a/n)/(1-Q) := by dsimp [W]; field_simp; ring
    rw [iden,abs_div,abs_of_pos den]
    apply (div_le_iff₀ den).mpr
    have b := abs_sub Q (a/n)
    rw [abs_of_nonneg Q0,abs_of_nonneg (div_nonneg al nn.le)] at b
    nlinarith only [b,mul_le_mul_of_nonneg_left Qh (by positivity : 0≤2*(Q+a/n))]
  have an : a/n≤2 := by
    have b := div_le_div_of_nonneg_right au nn.le
    have n1 : 1≤n := (show (1:ℝ)≤cutoff L n d by exact_mod_cast geom.size).trans geom.interior.le
    exact (div_le_iff₀ nn).mpr (by linarith only [au,ti,n1])
  have w2 : |W|≤2 := by
    dsimp [W]; rw [abs_div,abs_of_pos den]; apply (div_le_iff₀ den).mpr
    rw [abs_le]; constructor <;> linarith only [Qh,an,div_nonneg al nn.le]
  change |((n-a)*Q/(1-Q))/(n*z₀)-1|≤_
  have ident : ((n-a)*Q/(1-Q))/(n*z₀)-1=W*(Q/z₀-1)+(W-1) := by dsimp [W]; field_simp; ring
  rw [ident]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have a1 := mul_le_mul w2 rel (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
  have a2 := diff.trans (mul_le_mul_of_nonneg_left aq (by norm_num))
  convert add_le_add a1 a2 using 1
  dsimp [K,A,h]; ring

end GTAll.ERCenter
