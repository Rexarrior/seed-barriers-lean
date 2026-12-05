import GTAll.CubicProfiles

namespace GTAll.CubicFold
open Set

structure Peak (T d B K L : ℝ) (F : ℝ → ℝ) (s : ℝ) : Prop where
  interior : s ∈ Ioo 0 (T/d^2)
  stationary : J T d F s = 0
  only_stationary : ∀ z ∈ I T d, derivWithin (barrier F) (I T d) z = 0 ↔ z=s
  left : StrictMonoOn (barrier F) (Icc 0 s)
  right : StrictAntiOn (barrier F) (Icc s (T/d^2))
  maximum : ∀ z ∈ I T d, z ≠ s → barrier F z < barrier F s

/-- Uniform estimates at the true maximizer, in scale-free units. -/
theorem center {T d B K L C c W : ℝ} {F : ℝ → ℝ} (h : Data T d B K L C F)
    (hb : 0 < B) (hl : 0 < L) (hQT : Q B K L T < -1) (hc : 0 < c)
    (hD : c ≤ D B K L) (hKD : c ≤ K+D B K L) (hlW : L ≤ W)
    (hR : T/d^2 < 1) (hQ : 10*W^2/d < 1)
    (hcurv : (W+W*(20*W^2/c))/d < c/2)
    (prof : ∀ x ∈ Icc 0 T, let z := x/d^2
      1/2 ≤ 1-F z ∧ |d*J T d F z-Q B K L x| ≤ 10*W^2/d ∧
      |d^3*barrier F z-P B K L x| ≤ 10*W^2/d ∧ |der 2 T d F z/d-(K+L*x)| ≤ W/d) :
    ∃ s, Peak T d B K L F s ∧
      |d^2*s-S B K L| ≤ (20*W^2/c)/d ∧
      |d^3*barrier F s-A B K L| ≤ 10*W^2/d ∧
      |der 2 T d F s/d-D B K L| ≤ (W+W*(20*W^2/c))/d := by
  have hd := h.dpos
  have hd2 := sq_pos_of_pos hd
  have g := geometry hb hl h.Tpos hQT
  let s₀ := S B K L
  let a₀ := A B K L
  let E := 10*W^2/d
  let e := (20*W^2/c)/d
  have W0 : 0 ≤ W := by linarith
  have norm (z : ℝ) (hz : z ∈ I T d) : d^2*z ∈ Icc 0 T := by
    exact ⟨mul_nonneg hd2.le hz.1,by simpa only [mul_comm] using (le_div_iff₀ hd2).mp hz.2⟩
  have norm_inv (z : ℝ) : d^2*z/d^2=z := by field_simp
  have loc (z : ℝ) (hz : z ∈ I T d) (hj : J T d F z=0) : |d^2*z-s₀| ≤ e := by
    have q := (prof _ (norm z hz)).2.1
    rw [norm_inv,hj,mul_zero,zero_sub,abs_neg,g.2.2.2.2.2.2.2.2.1 _] at q
    have hk : c ≤ K+D B K L+L*(d^2*z) := by linarith [mul_nonneg hl.le (norm z hz).1]
    rw [abs_div,abs_mul,abs_of_pos (hc.trans_le hk),abs_of_pos (by norm_num : (0:ℝ)<2)] at q
    change |d^2*z-S B K L| ≤ (20*W^2/c)/d
    rw [abs_sub_comm,le_div_iff₀ hd,le_div_iff₀ hc]
    have a := mul_le_mul_of_nonneg_left hk (abs_nonneg (S B K L-d^2*z))
    have t := (le_div_iff₀ hd).mp q
    nlinarith only [t,mul_le_mul_of_nonneg_right a hd.le]
  have den (z : ℝ) (hz : z ∈ I T d) : F z < 1 := by
    have he := (prof _ (norm z hz)).1; rw [norm_inv] at he; linarith
  have start : J T d F 0 > 0 := by
    have b := h.first
    unfold J; rw [h.zero]; simp only [sub_zero, mul_one,one_mul]
    exact pos_of_mul_pos_right (b ▸ hb) hd.le
  have finish : J T d F (T/d^2) < 0 := by
    have q := (abs_le.mp (prof _ ⟨h.Tpos.le,le_rfl⟩).2.1).2
    have neg : d*J T d F (T/d^2) < 0 := by linarith
    exact neg_of_mul_neg_right neg hd.le
  have cur {z : ℝ} (hz : z ∈ I T d) (he : |d^2*z-s₀| ≤ e) :
      |der 2 T d F z/d-D B K L| ≤ (W+W*(20*W^2/c))/d := by
    have h1 := (prof _ (norm z hz)).2.2.2; rw [norm_inv] at h1
    have eq : der 2 T d F z/d-D B K L =
        (der 2 T d F z/d-(K+L*(d^2*z))) + L*(d^2*z-s₀) := by
      change _ = _ + L*(d^2*z-S B K L)
      rw [← g.2.2.2.2.2.1]; ring
    rw [eq]; apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos hl]
    have h2 := mul_le_mul hlW he (abs_nonneg _) W0
    calc
      _ ≤ W/d+W*e := add_le_add h1 h2
      _ = _ := by dsimp [e]; ring
  obtain ⟨s,hs,hj,unique,inc,dec⟩ := unique_peak h hR start finish den (by
    intro a ha b hb' ja jb z hz
    have za : d^2*a ≤ d^2*z := mul_le_mul_of_nonneg_left hz.1.le hd2.le
    have zb : d^2*z ≤ d^2*b := mul_le_mul_of_nonneg_left hz.2.le hd2.le
    have he : |d^2*z-s₀| ≤ e := abs_le.mpr ⟨by linarith [(abs_le.mp (loc a ha ja)).1],
      by linarith [(abs_le.mp (loc b hb' jb)).2]⟩
    have hc2 := (abs_le.mp (cur ⟨ha.1.trans hz.1.le,hz.2.le.trans hb'.2⟩ he)).1
    have hp : 0 < der 2 T d F z/d := by linarith
    simpa only [zero_mul] using (lt_div_iff₀ hd).mp hp)
  have hsi : s ∈ I T d := ⟨hs.1.le,hs.2.le⟩
  have mx (z : ℝ) (hz : z ∈ I T d) (hne : z ≠ s) : barrier F z < barrier F s := by
    rcases lt_or_gt_of_ne hne with hz'|hz'
    · exact inc ⟨hz.1,hz'.le⟩ ⟨hs.1.le,le_rfl⟩ hz'
    · exact dec ⟨le_rfl,hs.2.le⟩ ⟨hz'.le,hz.2⟩ hz'
  have hloc := loc s hsi hj
  have hs0 : s₀ ∈ Icc 0 T := ⟨g.1.le,g.2.1.le⟩
  have hmodel : barrier F (s₀/d^2) ≤ barrier F s := by
    rcases eq_or_ne (s₀/d^2) s with eq | ne
    · rw [eq]
    · exact (mx _ ⟨div_nonneg hs0.1 hd2.le,div_le_div_of_nonneg_right hs0.2 hd2.le⟩ ne).le
  have au := (abs_le.mp (prof _ (norm s hsi)).2.2.1).2
  rw [norm_inv] at au
  have al := (abs_le.mp (prof _ hs0).2.2.1).1
  have modelMax := g.2.2.2.2.2.2.2.2.2 _ (norm s hsi).1
  change -_ ≤ _ - A B K L at al
  refine ⟨s,⟨hs,hj,unique,inc,dec,mx⟩,hloc,abs_le.mpr ⟨?_,?_⟩,cur hsi hloc⟩
  · linarith only [al,mul_le_mul_of_nonneg_left hmodel (pow_nonneg hd.le 3)]
  · linarith only [au,modelMax]

end GTAll.CubicFold
