import GTAll.FixedOrderProfiles

namespace GTAll.FixedOrder
open Set

noncomputable def heightFrac (k : ℕ) : ℝ := ((k+1 : ℕ) : ℝ)/(k+2 : ℕ)

structure Conclusion (k : ℕ) (T r e b C : ℝ) (F : ℝ → ℝ) (s : ℝ) : Prop where
  interior : s ∈ Ioo 0 (T*r)
  maximum : ∀ z ∈ Icc 0 (T*r), z ≠ s → barrier F z < barrier F s
  location : |s/r-1| ≤ C*(r+e)
  height : |barrier F s/(heightFrac k*b*r)-1| ≤ C*(r+e)
  upper_margin : ∀ γ : ℝ, 0 < γ → ∀ a : ℝ, (1+γ)*barrier F s ≤ a →
    ∀ z ∈ Icc 0 (T*r), γ*(b*r)/8 ≤ drift F a z
  lower_margin : ∀ γ : ℝ, 0 < γ → ∀ a : ℝ, a ≤ (1-γ)*barrier F s →
    drift F a s ≤ -(γ*(b*r)/8)

private theorem profile_max (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : model k x ≤ heightFrac k := by
  unfold model heightFrac
  have h : (0:ℝ) < (k+2 : ℕ) := by positivity
  rw [sub_div',div_le_div_iff_of_pos_right h]
  · have hh := one_add_mul_sub_le_pow (show (-1:ℝ) ≤ x by linarith) (k+2)
    push_cast at *
    linarith
  · exact h.ne'

private theorem root_stability (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |x-1| ≤ |1-x^(k+1)| := by
  rcases le_total x 1 with h | h
  · have p : x^(k+1) ≤ x := by
      rw [pow_succ]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hx h) hx
    rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr (p.trans h))]
    linarith
  · have p := le_self_pow₀ h (Nat.succ_ne_zero k)
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr (h.trans p))]
    linarith

theorem quantitative_fold {k : ℕ} {T r e b f M : ℝ} {F : ℝ → ℝ}
    (h : Jet k (T*r) b f M F) (hT : 1 < T) (hb : 0 < b) (hb1 : b < 1)
    (hf : 0 < f) (hr : 0 < r) (he : 0 ≤ e)
    (hrpow : f*r^(k+1) = (k+1).factorial*b) (hMe : M*r = e*f)
    (he1 : r+e < 1) (ht : T*(r+e) < 1) (hsmall : 3*cap k T*(r+e) < 1/2)
    (hgap : errorConst k T*(r+e) < T^(k+1)-1)
    (hheight : errorConst k T*(r+e) < 1/4) :
    ∃ s, Conclusion k T r e b (2*errorConst k T) F s := by
  have ht0 : 0 < T := by linarith
  have hU : 0 ≤ cap k T := by unfold cap; positivity
  have prof {x : ℝ} (hx : x ∈ Icc 0 T) := uniform_profiles h hr hb hb1 he (show e ≤ 1 by linarith) hrpow hMe
    (show 3*cap k T*r ≤ 1/2 by nlinarith only [hsmall,mul_nonneg hU he]) hx
  have normx (z : ℝ) (hz : z ∈ Icc 0 (T*r)) : z/r ∈ Icc 0 T :=
    ⟨div_nonneg hz.1 hr.le,(div_le_iff₀ hr).mpr hz.2⟩
  have rescale (z : ℝ) : r*(z/r) = z := by field_simp
  have den (z : ℝ) (hz : z ∈ Icc 0 (T*r)) : 1/2 ≤ 1-F z := by
    simpa only [rescale] using (prof (normx z hz)).1
  have hend := (abs_le.mp (prof (show T ∈ Icc 0 T from ⟨ht0.le,le_rfl⟩)).2.1).2
  rw [mul_comm r T] at hend
  have htneg : J F (T*r) (T*r) < 0 := by
    have hn : J F (T*r) (T*r)/b < 0 := by linarith
    simpa only [zero_mul] using (div_lt_iff₀ hb).mp hn
  have hmpos : 0 ≤ M := by
    apply nonneg_of_mul_nonneg_left (b := r) _ hr
    rw [hMe]; positivity
  obtain ⟨s,hs,hsJ,hmax⟩ := strict_peak h hb (by nlinarith only [ht,mul_nonneg ht0.le he])
    (fun z hz => by
      have v := mul_le_mul_of_nonneg_left hz.2.le hmpos
      nlinarith only [v,congrArg (· * T) hMe,mul_lt_mul_of_pos_right
        (show T*e < 1 by nlinarith only [ht,mul_nonneg ht0.le hr.le]) hf])
    (fun z hz => by linarith [den z hz]) htneg
  have hsi : s ∈ Icc 0 (T*r) := ⟨hs.1.le,hs.2.le⟩
  have maxle (z : ℝ) (hz : z ∈ Icc 0 (T*r)) : barrier F z ≤ barrier F s := by
    rcases eq_or_ne z s with rfl | hn
    · exact le_rfl
    · exact (hmax z hz hn).le
  have ps := prof (normx s hsi)
  rw [rescale,hsJ,zero_div,zero_sub,abs_neg] at ps
  have loc := (root_stability k (normx s hsi).1).trans ps.2.1
  have rmem : r ∈ Icc 0 (T*r) := ⟨hr.le,by nlinarith only [mul_nonneg (sub_nonneg.mpr hT.le) hr.le]⟩
  have pr := (prof (show (1:ℝ) ∈ Icc 0 T from ⟨zero_le_one,hT.le⟩)).2.2
  have m1 : model k 1 = heightFrac k := by
    unfold model heightFrac
    rw [one_pow]; field_simp; ring
  rw [mul_one,m1] at pr
  have step := div_le_div_of_nonneg_right (maxle r rmem) (mul_nonneg hb.le hr.le)
  have err : |barrier F s/(b*r)-heightFrac k| ≤ errorConst k T*(r+e) := by
    exact abs_le.mpr ⟨by linarith [(abs_le.mp pr).1],
      by linarith [(abs_le.mp ps.2.2).2,profile_max k (normx s hsi).1]⟩
  have qlo : (1/2:ℝ) ≤ heightFrac k := by
    unfold heightFrac
    rw [le_div_iff₀ (by positivity)]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have qpos : 0 < heightFrac k := by linarith
  have hbr := mul_pos hb hr
  have hval : b*r/4 ≤ barrier F s := by
    have hh : 1/4 ≤ barrier F s/(b*r) := by linarith [(abs_le.mp err).1]
    linarith only [(le_div_iff₀ hbr).mp hh]
  have hE : 0 ≤ errorConst k T*(r+e) := by unfold errorConst; positivity
  refine ⟨s,hs,hmax,by linarith only [loc,hE],?_,?_,?_⟩
  · have iden : barrier F s/(heightFrac k*b*r)-1 =
        (barrier F s/(b*r)-heightFrac k)/heightFrac k := by field_simp; ring
    rw [iden,abs_div,abs_of_pos qpos,div_le_iff₀ qpos]
    nlinarith only [err,mul_le_mul_of_nonneg_left qlo hE]
  · intro γ hγ a ha z hz
    have ht' := mul_le_mul_of_nonneg_left hval hγ.le
    have hmargin : γ*(b*r)/4 ≤ a-barrier F z := by linarith [maxle z hz]
    rw [drift_factor F a z (by linarith [den z hz])]
    nlinarith only [mul_le_mul (den z hz) hmargin (by positivity)
      (show 0 ≤ 1-F z by linarith [den z hz])]
  · intro γ hγ a ha
    have hmargin : γ*(b*r)/4 ≤ barrier F s-a := by
      linarith [mul_le_mul_of_nonneg_left hval hγ.le]
    rw [drift_factor F a s (by linarith [den s hsi])]
    nlinarith only [mul_le_mul (den s hsi) hmargin (by positivity)
      (show 0 ≤ 1-F s by linarith [den s hsi])]

end GTAll.FixedOrder
