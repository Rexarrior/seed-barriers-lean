import GTAll.ERIntensity

namespace GTAll.ERCenter

open Set GTAll.Rows

private theorem secant {F G : ℝ → ℝ} {l r a b : ℝ}
    (der : ∀ t∈Icc l r,HasDerivAt F (G t) t) (ha : a∈Icc l r) (hb : b∈Icc l r) (ab : a<b) :
    ∃ t∈Ioo a b,F b-F a=G t*(b-a) := by
  have subset := Icc_subset_Icc ha.1 hb.2
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope F G ab
    (fun u hu => (der u (subset hu)).continuousAt.continuousWithinAt)
    (fun u hu => der u (subset ⟨hu.1.le,hu.2.le⟩))
  exact ⟨t,ht,((eq_div_iff (sub_ne_zero.mpr ab.ne')).mp eq).symm⟩

structure IntensityPeak (L v q : ℝ) (g : ℕ → ℝ) (root : ℝ) : Prop where
  interior : root∈Ioo 0 (L*v^2)
  stationary : numerator v g root=0
  maximum : ∀ x∈Icc 0 (L*v^2),x≠root → seedHeight v g x<seedHeight v g root
  residual : ∀ x∈Icc 0 (L*v^2), q/8*|x-root|≤|numerator v g x|
  loss : ∀ x∈Icc 0 (L*v^2), |seedHeight v g x-seedHeight v g root|≤16*(x-root)^2

theorem poisson_peak {c q L d : ℝ} {g : ℕ → ℝ} (hc : 0<c) (hq : 0<q)
    (large : 1+16*c/q<L) (dp : 0<d) (law : ThresholdLaw c q d g)
    (geom : IntensityGeometry L (1/d) q g) :
    ∃ root,IntensityPeak L (1/d) q g root := by
  let v := 1/d
  let T := L*v^2
  let J := numerator v g
  let H := seedHeight v g
  have vp : 0<v := one_div_pos.mpr dp
  have Tpos := geom.positive
  have h0 : J 0=c*v^2 := by
    simp [J,numerator,response_zero,delta,law.zero,law.first,v]; ring
  have slope {a b : ℝ} (ha : a∈Icc 0 T) (hb : b∈Icc 0 T) (ab : a<b) :
      q/8*(b-a)≤J a-J b ∧ J a-J b≤4*(b-a) := by
    obtain ⟨t,ht,eq⟩ := secant (fun x hx => (geom.numBound x hx).1) ha hb ab
    have ti : t∈Icc 0 T := ⟨ha.1.trans ht.1.le,ht.2.le.trans hb.2⟩
    have bd := (geom.numBound t ti).2
    change J b-J a=_ at eq
    constructor <;> linarith only [eq,mul_le_mul_of_nonneg_right bd.1 (sub_nonneg.mpr ab.le),
      mul_le_mul_of_nonneg_right bd.2 (sub_nonneg.mpr ab.le)]
  have Z : (0:ℝ)∈Icc 0 T := left_mem_Icc.mpr Tpos.le
  have E : T∈Icc 0 T := right_mem_Icc.mpr Tpos.le
  have last : J T<0 := by
    have prod := (div_lt_iff₀ hq).mp (show 16*c/q<L-1 by linarith)
    have gap : c<q/8*L := by nlinarith only [prod,hc,hq]
    have neg := (slope Z E Tpos).1
    rw [h0,sub_zero] at neg
    dsimp only [T] at neg ⊢
    nlinarith only [neg,mul_lt_mul_of_pos_right gap (sq_pos_of_pos vp)]
  have cj : ContinuousOn J (Icc 0 T) := fun x hx => (geom.numBound x hx).1.continuousAt.continuousWithinAt
  have j0 : 0<J 0 := h0 ▸ mul_pos hc (sq_pos_of_pos vp)
  obtain ⟨root,hi,jr⟩ := intermediate_value_Icc' Tpos.le cj (show (0:ℝ)∈Icc (J T) (J 0) from ⟨last.le,j0.le⟩)
  have inside : root∈Ioo 0 T := ⟨lt_of_le_of_ne hi.1 (fun h => j0.ne' (h.symm ▸ jr)),
    lt_of_le_of_ne hi.2 (fun h => last.ne (h ▸ jr))⟩
  have mag (x : ℝ) (hx : x∈Icc 0 T) : q/8*|x-root|≤|J x| ∧ |J x|≤4*|x-root| := by
    rcases lt_trichotomy x root with a|rfl|a
    · obtain ⟨lo,up⟩ := slope hx hi a; rw [jr,sub_zero] at lo up
      have p : 0≤J x := (mul_nonneg (by positivity) (sub_nonneg.mpr a.le)).trans lo
      rw [abs_of_nonpos (sub_nonpos.mpr a.le),abs_of_nonneg p,neg_sub]
      exact ⟨lo,up⟩
    · simp [jr]
    · obtain ⟨lo,up⟩ := slope hi hx a; rw [jr,zero_sub] at lo up
      have p : J x≤0 := by linarith only [lo,mul_nonneg (by positivity : (0:ℝ)≤q/8) (sub_nonneg.mpr a.le)]
      rw [abs_of_nonneg (sub_nonneg.mpr a.le),abs_of_nonpos p]
      exact ⟨lo,up⟩
  have deltaH {a b : ℝ} (ha : a∈Icc 0 T) (hb : b∈Icc 0 T) (ab : a<b) :
      ∃ t∈Ioo a b,H b-H a=(J t/(1-response g t)^2)*(b-a) := secant geom.heightDeriv ha hb ab
  have strict (x : ℝ) (hx : x∈Icc 0 T) (ne : x≠root) : H x<H root := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · obtain ⟨t,ht,eq⟩ := deltaH hx hi lt
      have ti : t∈Icc 0 T := ⟨hx.1.trans ht.1.le,ht.2.le.trans hi.2⟩
      have p := (slope ti hi ht.2).1; rw [jr,sub_zero] at p
      have jp : 0<J t := (mul_pos (by positivity) (sub_pos.mpr ht.2)).trans_le p
      have den : 0<1-response g t := by linarith [(geom.den t ti).2]
      exact sub_pos.mp (eq ▸ mul_pos (div_pos jp (sq_pos_of_pos den)) (sub_pos.mpr lt))
    · obtain ⟨t,ht,eq⟩ := deltaH hi hx lt
      have ti : t∈Icc 0 T := ⟨hi.1.trans ht.1.le,ht.2.le.trans hx.2⟩
      have p := (slope hi ti ht.1).1; rw [jr,zero_sub] at p
      have jp : J t<0 := by linarith only [p,mul_pos (by positivity : (0:ℝ)<q/8) (sub_pos.mpr ht.1)]
      have den : 0<1-response g t := by linarith [(geom.den t ti).2]
      exact sub_neg.mp (eq ▸ mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos jp (sq_pos_of_pos den)) (sub_pos.mpr lt))
  refine ⟨root,inside,jr,strict,fun x hx => (mag x hx).1,?_⟩
  intro x hx
  have interval {a b : ℝ} (ha : a∈Icc 0 T) (hb : b∈Icc 0 T) (ab : a<b) (edge : a=root ∨ b=root) :
      |H b-H a|≤16*(b-a)^2 := by
    obtain ⟨t,ht,eq⟩ := deltaH ha hb ab
    have ti : t∈Icc 0 T := ⟨ha.1.trans ht.1.le,ht.2.le.trans hb.2⟩
    have dist : |t-root|≤b-a := by rcases edge with rfl|rfl <;> rw [abs_le] <;> constructor <;> linarith [ht.1,ht.2]
    have den : 1/2≤1-response g t := by linarith [(geom.den t ti).2]
    have sq : 1/4≤(1-response g t)^2 := by nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) den 2]
    have top : |J t|≤4*(b-a) := (mag t ti).2.trans (mul_le_mul_of_nonneg_left dist (by norm_num))
    have qdiv := div_le_div₀ ((abs_nonneg _).trans top) top (by norm_num : (0:ℝ)<1/4) sq
    rw [eq,abs_mul,abs_div,abs_of_nonneg (sq_nonneg (1-response g t)),abs_of_nonneg (sub_nonneg.mpr ab.le)]
    nlinarith only [mul_le_mul_of_nonneg_right qdiv (sub_nonneg.mpr ab.le)]
  rcases lt_trichotomy x root with lt|rfl|lt
  · have b := interval hx hi lt (Or.inr rfl)
    rw [abs_sub_comm]; convert b using 1; ring
  · simp
  · exact interval hi hx lt (Or.inl rfl)

end GTAll.ERCenter
