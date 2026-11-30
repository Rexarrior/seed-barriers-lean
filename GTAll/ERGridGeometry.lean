import GTAll.ERScale

namespace GTAll.ERCenter

open Set Filter GTAll.Rows

structure GridGeometry (c q L d n : ℝ) (g : ℕ → ℝ) : Prop where
  dn : 1≤d
  pop : 0<n
  rate : d/n<1
  curv : q/2≤s g
  size : 1≤cutoff L n d
  interior : (cutoff L n d:ℝ)<n
  zone : ∀ j≤cutoff L n d,(j:ℝ)/n≤L/d^3
  decreasing : StrictAntiOn (slope n (d/n) g) (Iio (cutoff L n d))
  negative : slope n (d/n) g (cutoff L n d-1)<0
  approximation : ∀ j≤cutoff L n d,
    |slope n (d/n) g j-(c/d-s g*d^2*(j/n))|≤12*L^2/d^3

theorem grid_geometry (c q L : ℝ) (hc : 0<c) (hq : 0<q) (large : 1+16*c/q<L) :
    ∀ᶠ d : ℝ in atTop, ∀ n : ℝ,d^5≤n → ∀ g : ℕ → ℝ,ThresholdLaw c q d g → GridGeometry c q L d n g := by
  have L1 : 1<L := by linarith [div_pos (mul_pos (by norm_num : (0:ℝ)<16) hc) hq]
  have Lp : 0<L := by linarith
  filter_upwards [eventually_ge_atTop (3:ℝ),inverse_small 1 1 (by decide) _ (half_pos hq),
    inverse_small L 3 (by decide) 1 zero_lt_one,inverse_small (8*L) 2 (by decide) _ (half_pos hq),
    inverse_small (12*L^2) 2 (by decide) c hc] with d dh qs short err eps
  intro n hn g law
  have dp : 0<d := by linarith
  have nn := (pow_pos dp 5).trans_le hn
  have d1 : 1≤d := by linarith
  have d2 : 4≤d^2 := by nlinarith [sq_nonneg (d-3)]
  have d3p := pow_pos dp 3
  have d2p := pow_pos dp 2
  have p0 := div_nonneg dp.le nn.le
  have p1 : d/n<1 := by
    apply (div_lt_one nn).mpr
    have u : d^3≤d^5 := pow_le_pow_right₀ d1 (by decide)
    nlinarith [mul_nonneg (sub_nonneg.mpr d2) dp.le]
  have cs := coefficient_range law hc dp (by simpa using qs.le)
  let M := cutoff L n d
  have m := cutoff_bounds Lp dp nn
  have z : (4:ℝ)≤L*n/d^3 := by
    apply (le_div_iff₀ d3p).mpr
    calc
      4*d^3 ≤ d^2*d^3 := mul_le_mul_of_nonneg_right d2 d3p.le
      _ = d^5 := by ring
      _ ≤ n := hn
      _ ≤ L*n := le_mul_of_one_le_left nn.le L1.le
  have m0 : 1≤M := by
    have lo : (3:ℝ)<M := by linarith only [m.2,z]
    exact_mod_cast (show (1:ℝ)≤M by linarith)
  have mlt : (M:ℝ)<n := by
    have fs := (div_lt_iff₀ d3p).mp short
    apply m.1.trans_lt
    apply (div_lt_iff₀ d3p).mpr
    nlinarith only [mul_lt_mul_of_pos_right fs nn]
  have zone (j : ℕ) (hj : j≤M) : (j:ℝ)/n≤L/d^3 := by
    apply (div_le_iff₀ nn).mpr
    calc
      (j:ℝ) ≤ M := by exact_mod_cast hj
      _ ≤ _ := m.1.trans_eq (by ring)
  have ap (j : ℕ) (hj : j≤M) := local_slope law d1 nn p1.le j
    ((show (j:ℝ)≤M by exact_mod_cast hj).trans mlt.le) (zone j hj)
  refine ⟨d1,nn,p1,cs.1,m0,mlt,zone,?_,?_,ap⟩
  · apply strictAntiOn_of_succ_lt ordConnected_Iio
    intro j _ hj _
    have jt : j<M := hj
    have nj : (j:ℝ)+1<n := by simpa using (show ((j+1:ℕ):ℝ)≤M by exact_mod_cast (Nat.succ_le_of_lt jt)).trans_lt mlt
    have b := bin_lipschitz p0 p1.le (delta (delta g)) 8 (fun k => by
      have bo (v : ℕ) : |g v|≤1 := by rw [abs_of_nonneg (law.support v).1]; exact (law.support v).2
      convert GTAll.Prescribed.abs_delta bo 3 k using 1; norm_num) j
    have jz := zone j jt.le
    have cov : j*(d/n)*8 ≤ 8*L/d^2 := by
      convert mul_le_mul_of_nonneg_right jz (by positivity : (0:ℝ)≤8*d) using 1 <;> field_simp <;> ring
    have pos : 0<bin (d/n) j (delta (delta g)) := by
      have low := (abs_le.mp b).1
      change _≤bin (d/n) j (delta (delta g))-s g at low
      linarith only [low,cov,err,cs.1]
    apply sub_neg.mp
    change slope n (d/n) g (j+1)-slope n (d/n) g j < 0
    rw [slope_step]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (div_pos dp nn))) pos
  · let j := M-1
    have jle : j≤M := Nat.sub_le _ _
    have eq : (j:ℝ)=(M:ℝ)-1 := by exact_mod_cast (Nat.cast_sub m0 : ((M-1:ℕ):ℝ)=_)
    have jl : (L*n/d^3)/2 ≤ (j:ℝ) := by rw [eq]; linarith only [m.2,z]
    have lower : (L/d^3)/2≤(j:ℝ)/n := by
      apply (le_div_iff₀ nn).mpr
      convert jl using 1; ring
    have cL : 4*c<q*L/4 := by
      have tmp := (div_lt_iff₀ hq).mp (show 16*c/q<L-1 by linarith)
      nlinarith only [tmp,hq]
    have b0 := mul_le_mul cs.1 lower (by positivity : (0:ℝ)≤L/d^3/2) ((half_pos hq).le.trans cs.1)
    have b1 := mul_le_mul_of_nonneg_right b0 d2p.le
    have q1 : q*L/(4*d)≤s g*d^2*(j/n) := by
      convert b1 using 1 <;> field_simp <;> ring
    have sc0 : 4*c/d<q*L/(4*d) := by
      convert div_lt_div_of_pos_right cL dp using 1; ring
    have sc := sc0.trans_le q1
    have er : 12*L^2/d^3<c/d := by
      convert div_lt_div_of_pos_right eps dp using 1; ring
    have sc' : 4*(c/d)<s g*d^2*(j/n) := by convert sc using 1; ring
    have edge := (abs_le.mp (ap j jle)).2
    change slope n (d/n) g j<0
    linarith only [edge,sc',er,div_pos hc dp]

end GTAll.ERCenter
