import GTAll.ERRegime
import GTAll.ERBudget

namespace GTAll.ERFixedMargin

open GTAll.ERCenter GTAll.Rows Filter GTAll

set_option autoImplicit false

noncomputable def seedFraction (c s d : ℝ) := c^2/(2*s*d^4)

private theorem expansion_bound (c q : ℝ) (hc : 0<c) (hq : 0<q) :
    ∃ K : ℝ,1≤K ∧ ∀ d : ℝ,1≤d → 1/d≤q/2 → ∀ g,ThresholdLaw c q d g →
    |expansion c (s g) (third g) (fourth g) d-seedFraction c (s g) d|≤K/d^6 := by
  let R := 32+c+2/q
  have hf : Continuous highTerms := by
    unfold highTerms sixth seventh eighth eighthNum leadingHeight quadraticShift leading
    fun_prop
  obtain ⟨K,one,bnd⟩ := compact_formula R highTerms hf
  refine ⟨K,one,?_⟩
  intro d d1 dq g law
  have dp : 0<d := by linarith
  let P := coefficientData (1/d) c (s g) (third g) (fourth g) 0 0
  have coeff := coefficient_range law hc dp dq
  have sp : 0<s g := (half_pos hq).trans_le coeff.1
  have inv : 1/s g≤2/q := (div_le_div_iff₀ sp hq).mpr (by linarith only [coeff.1])
  have hg (j : ℕ) : |g j|≤1 := by rw [abs_of_nonneg (law.support j).1]; exact (law.support j).2
  have r : |third g|≤8 := by convert GTAll.Prescribed.abs_delta hg 3 0 using 1; norm_num
  have u : |fourth g|≤16 := by convert GTAll.Prescribed.abs_delta hg 4 0 using 1; norm_num
  have d0 := one_div_pos.mpr dp
  have dl : 1/d≤1 := (div_le_one dp).mpr d1
  have qr : 0<2/q := by positivity
  have i0 := one_div_pos.mpr sp
  have all (i : Coordinate) : |P i|≤R := by
    cases i <;> dsimp [P,coefficientData,R] <;>
      first | rw [abs_of_pos d0]; linarith | rw [abs_of_pos hc]; linarith |
        rw [abs_of_pos i0]; linarith | rw [abs_zero]; linarith | linarith only [r,u,coeff.2,qr,hc]
  have units := (trial_units (c:=c) (r:=third g) (u:=fourth g) (e:=0) (f:=0) sp.ne' dp.ne').2
  have id : expansion c (s g) (third g) (fourth g) d-seedFraction c (s g) d=highTerms P/d^6 := by
    rw [←units]
    change (1/d)^4*(leadingHeight P+(1/d)^2*highTerms P)-_=_
    dsimp only [leadingHeight,leading,P,coefficientData,seedFraction]
    ring
  rw [id,abs_div,abs_of_pos (pow_pos dp 6)]
  exact div_le_div_of_nonneg_right (bnd P all) (pow_nonneg dp.le _)

theorem peak_first_order (c q L : ℝ) (hc : 0<c) (hq : 0<q) (large : 1+16*c/q<L) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ d : ℝ in atTop,∀ n : ℕ,d^5≤n → ∀ g,ThresholdLaw c q d g →
    ∃ k,Maximizes (height n (d/n) g) (cutoff L n d) k ∧
      |height n (d/n) g k-n*seedFraction c (s g) d|≤n*K/d^6 := by
  obtain ⟨U,V,_,Vp,grid⟩ := center_bounds c q L hc hq large
  obtain ⟨K,K1,exp⟩ := expansion_bound c q hc hq
  have Lp : 0<L := by linarith [div_pos (mul_pos (by norm_num : (0:ℝ)<16) hc) hq]
  refine ⟨V+4*L+16+K,by linarith,?_⟩
  filter_upwards [grid,eventually_ge_atTop (1:ℝ),inverse_small 1 1 (by decide) _ (half_pos hq)] with d cert d1 dif
  intro n n5 g law
  obtain ⟨k,z,h⟩ := cert n n5 g law
  refine ⟨k,(h.times k).mpr (Or.inl rfl),?_⟩
  have dp : 0<d := by linarith
  have nn := (pow_pos dp 5).trans_le n5
  have expErr := mul_le_mul_of_nonneg_left (exp d d1 (by simpa using dif.le) g law) nn.le
  have norm : (n:ℝ)*|expansion c (s g) (third g) (fourth g) d-seedFraction c (s g) d|=
      |n*expansion c (s g) (third g) (fourth g) d-n*seedFraction c (s g) d| := by
    rw [←mul_sub,abs_mul,abs_of_pos nn]
  rw [norm] at expErr
  have result := (abs_sub_le (height n (d/n) g k) (n*expansion c (s g) (third g) (fourth g) d) _).trans
    (add_le_add h.expansionBound expErr)
  apply result.trans
  have smallV := div_le_div_of_nonneg_left Vp.le (pow_pos dp 6) (pow_le_pow_right₀ d1 (show 6≤9 by decide))
  have smallL : 4*L/d≤(n:ℝ)*(4*L)/d^6 := by
    apply (div_le_div_iff₀ dp (pow_pos dp 6)).mpr
    convert mul_le_mul_of_nonneg_right n5 (by positivity : 0≤4*L*d) using 1 <;> ring
  have small16 : 16*d^2/(n:ℝ)≤(n:ℝ)*16/d^6 := by
    apply (div_le_div_iff₀ nn (pow_pos dp 6)).mpr
    have a : d^8≤(d^5)^2 := by rw [←pow_mul]; exact pow_le_pow_right₀ d1 (by decide)
    nlinarith only [a.trans (pow_le_pow_left₀ (pow_nonneg dp.le _) n5 2)]
  linarith only [mul_le_mul_of_nonneg_left smallV nn.le,smallL,small16,
    show (n:ℝ)*(V+4*L+16+K)/d^6=n*(V/d^6)+n*(4*L)/d^6+n*16/d^6+n*(K/d^6) by ring]

end GTAll.ERFixedMargin
