import GTAll.CubicTaylor
import GTAll.FixedOrderPeak

namespace GTAll.CubicFold
open Set

noncomputable def J (T d : ℝ) (F : ℝ → ℝ) (x : ℝ) := 1-F x-(1-x)*der 1 T d F x

variable {T d B K L C : ℝ} {F : ℝ → ℝ}

theorem within_derivative (h : Data T d B K L C F) (n : ℕ) (hn : n < 4) {x : ℝ} (hx : x ∈ I T d) :
    HasDerivWithinAt (der n T d F) (der (n+1) T d F x) (I T d) x := by
  have hu := uniqueDiffOn_Icc (div_pos h.Tpos (sq_pos_of_pos h.dpos))
  have hf := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := 4) hu).mp h.smooth
  have hh := (hf.2 n hn x hx).hasDerivWithinAt
  simpa only [der,iteratedDerivWithin_succ] using hh

theorem deriv_J (h : Data T d B K L C F) {x : ℝ} (hx : x ∈ I T d) :
    HasDerivWithinAt (J T d F) (-(1-x)*der 2 T d F x) (I T d) x := by
  have dF : HasDerivWithinAt F (der 1 T d F x) (I T d) x := by
    simpa only [der,iteratedDerivWithin_zero] using within_derivative h 0 (by decide) hx
  have one := (hasDerivAt_const x (1:ℝ)).hasDerivWithinAt (s := I T d)
  have var := (hasDerivAt_id x).hasDerivWithinAt (s := I T d)
  have dj := (one.sub dF).sub ((one.sub var).mul (within_derivative h 1 (by decide) hx))
  convert dj using 1; simp only [id_eq]; ring

theorem deriv_barrier (h : Data T d B K L C F) {x : ℝ} (hx : x ∈ I T d) (hF : F x < 1) :
    HasDerivWithinAt (barrier F) (J T d F x/(1-F x)^2) (I T d) x := by
  have dF : HasDerivWithinAt F (der 1 T d F x) (I T d) x := by
    simpa only [der,iteratedDerivWithin_zero] using within_derivative h 0 (by decide) hx
  have one := (hasDerivAt_const x (1:ℝ)).hasDerivWithinAt (s := I T d)
  have var := (hasDerivAt_id x).hasDerivWithinAt (s := I T d)
  have dh := (var.sub dF).div (one.sub dF) (sub_ne_zero.mpr hF.ne')
  convert dh using 1; unfold J; simp only [id_eq]; ring

/-- Rolle between hypothetical distinct stationary points only needs positive
    curvature between such points. Curvature may be negative to their left. -/
theorem unique_peak (h : Data T d B K L C F) (hR : T/d^2 < 1)
    (hleft : 0 < J T d F 0) (hright : J T d F (T/d^2) < 0)
    (den : ∀ x ∈ I T d, F x < 1)
    (curv : ∀ a ∈ I T d, ∀ b ∈ I T d, J T d F a = 0 → J T d F b = 0 →
      ∀ x ∈ Ioo a b, 0 < der 2 T d F x) :
    ∃ s ∈ Ioo 0 (T/d^2), J T d F s = 0 ∧
      (∀ x ∈ I T d, derivWithin (barrier F) (I T d) x = 0 ↔ x=s) ∧
      StrictMonoOn (barrier F) (Icc 0 s) ∧ StrictAntiOn (barrier F) (Icc s (T/d^2)) := by
  let R := T/d^2
  have hR0 : 0 < R := div_pos h.Tpos (sq_pos_of_pos h.dpos)
  have cJ : ContinuousOn (J T d F) (I T d) := fun _ hx => (deriv_J h hx).continuousWithinAt
  have cH : ContinuousOn (barrier F) (I T d) := fun x hx => (deriv_barrier h hx (den x hx)).continuousWithinAt
  have zeroU (a : ℝ) (ha : a ∈ I T d) (b : ℝ) (hb : b ∈ I T d)
      (hab : a < b) (ha0 : J T d F a=0) (hb0 : J T d F b=0) : False := by
    obtain ⟨x,hx,hh⟩ := exists_deriv_eq_zero hab (cJ.mono (Icc_subset_Icc ha.1 hb.2)) (ha0.trans hb0.symm)
    have hi := Icc_mem_nhds (ha.1.trans_lt hx.1) (hx.2.trans_le hb.2)
    have hh' := ((deriv_J h ⟨(ha.1.trans_lt hx.1).le,(hx.2.trans_le hb.2).le⟩).hasDerivAt hi).deriv
    have neg := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (show 0 < 1-x by linarith [hx.2,hb.2]))
      (curv a ha b hb ha0 hb0 x hx)
    linarith
  obtain ⟨s,hs,h0⟩ := intermediate_value_Icc' hR0.le cJ
    (show (0:ℝ) ∈ Icc (J T d F R) (J T d F 0) from ⟨hright.le,hleft.le⟩)
  have hs' : s ∈ Ioo 0 R :=
    ⟨lt_of_le_of_ne hs.1 (fun eq => hleft.ne' (eq.symm ▸ h0)),
     lt_of_le_of_ne hs.2 (fun eq => (show J T d F R ≠ 0 from hright.ne) (eq ▸ h0))⟩
  have uniq {x : ℝ} (hx : x ∈ I T d) (hx0 : J T d F x = 0) : x=s := by
    rcases lt_trichotomy x s with hlt | eq | hgt
    · exact (zeroU x hx s hs hlt hx0 h0).elim
    · exact eq
    · exact (zeroU s hs x hx hgt h0 hx0).elim
  have dH {x : ℝ} (hx : x ∈ Ioo 0 R) :
      deriv (barrier F) x = J T d F x/(1-F x)^2 := by
    have hi : x ∈ I T d := ⟨hx.1.le,hx.2.le⟩
    exact ((deriv_barrier h hi (den x hi)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv
  refine ⟨s,hs',h0,?_,?_,?_⟩
  · intro x hx
    rw [(deriv_barrier h hx (den x hx)).derivWithin (uniqueDiffOn_Icc hR0 x hx),
      div_eq_zero_iff, or_iff_left (pow_ne_zero _ (sub_ne_zero.mpr (den x hx).ne'))]
    exact ⟨uniq hx,fun e => e ▸ h0⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (cH.mono (Icc_subset_Icc le_rfl hs.2))
    intro x hx
    rw [interior_Icc] at hx
    have hxI : x ∈ I T d := ⟨hx.1.le,(hx.2.trans_le hs.2).le⟩
    rw [dH ⟨hx.1,hx.2.trans_le hs.2⟩]
    apply div_pos _ (sq_pos_of_pos (sub_pos.mpr (den x hxI)))
    apply lt_of_not_ge
    intro nh
    obtain ⟨y,hy,hy0⟩ := intermediate_value_Icc' hx.1.le
      (cJ.mono (Icc_subset_Icc le_rfl hxI.2)) (show (0:ℝ) ∈ Icc (J T d F x) (J T d F 0) from ⟨nh,hleft.le⟩)
    have e := uniq (show y ∈ I T d from ⟨hy.1,hy.2.trans hxI.2⟩) hy0
    linarith [hy.2,hx.2]
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (cH.mono (Icc_subset_Icc hs.1 le_rfl))
    intro x hx
    rw [interior_Icc] at hx
    have hxI : x ∈ I T d := ⟨(hs.1.trans_lt hx.1).le,hx.2.le⟩
    rw [dH ⟨hs.1.trans_lt hx.1,hx.2⟩]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (sub_pos.mpr (den x hxI)))
    apply lt_of_not_ge
    intro nh
    obtain ⟨y,hy,hy0⟩ := intermediate_value_Icc' hx.2.le
      (cJ.mono (Icc_subset_Icc hxI.1 le_rfl)) (show (0:ℝ) ∈ Icc (J T d F R) (J T d F x) from ⟨hright.le,nh⟩)
    have e := uniq (show y ∈ I T d from ⟨hxI.1.trans hy.1,hy.2⟩) hy0
    linarith [hy.1,hx.1]

end GTAll.CubicFold
