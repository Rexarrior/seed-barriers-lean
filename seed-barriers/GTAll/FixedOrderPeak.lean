import GTAll.FixedOrderTaylor

namespace GTAll.FixedOrder
open Set
noncomputable def J (F : ℝ → ℝ) (L x : ℝ) :=
  1-F x-(1-x)*iteratedDerivWithin 1 F (Icc 0 L) x

theorem strict_peak {k : ℕ} {F : ℝ → ℝ} {L b f M : ℝ}
    (h : Jet k L b f M F) (hb : 0 < b) (hL : L < 1)
    (hc : ∀ x ∈ Ioo 0 L, M*x < f)
    (hden : ∀ x ∈ Icc 0 L, F x < 1) (hend : J F L L < 0) :
    ∃ s ∈ Ioo 0 L, J F L s = 0 ∧ ∀ x ∈ Icc 0 L, x ≠ s → barrier F x < barrier F s := by
  have hd := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv
    (uniqueDiffOn_Icc h.length_pos)).mp h.smooth
  have cF := h.smooth.continuousOn
  have cD := hd.1 1 (by omega)
  have cJ : ContinuousOn (J F L) (Icc 0 L) :=
    (continuousOn_const.sub cF).sub ((continuousOn_const.sub continuousOn_id).mul cD)
  have ders (x : ℝ) (hx : x ∈ Ioo 0 L) :
      HasDerivAt F (iteratedDerivWithin 1 F (Icc 0 L) x) x ∧
      HasDerivAt (iteratedDerivWithin 1 F (Icc 0 L)) (iteratedDerivWithin 2 F (Icc 0 L) x) x := by
    have hn := Icc_mem_nhds hx.1 hx.2
    have hmem : x ∈ Icc 0 L := ⟨hx.1.le,hx.2.le⟩
    constructor
    · have d := (hd.2 0 (by omega) x hmem).hasDerivWithinAt.hasDerivAt hn
      simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using d
    · exact (iteratedDerivWithin_succ (n := 1) (f := F) (s := Icc 0 L) (x := x)) ▸
        (hd.2 1 (by omega) x hmem).hasDerivWithinAt.hasDerivAt hn
  have dec : StrictAntiOn (J F L) (Icc 0 L) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) cJ
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨dF,dD⟩ := ders x hx
    have one := hasDerivAt_const x (1:ℝ)
    have dJ := (one.sub dF).sub ((one.sub (hasDerivAt_id x)).mul dD)
    change deriv (fun x => 1-F x-(1-x)*iteratedDerivWithin 1 F (Icc 0 L) x) x < 0
    simp only [id_eq] at dJ
    rw [dJ.deriv]
    have dpos := positive_second h ⟨hx.1.le,hx.2.le⟩ hx.1 (hc x hx)
    nlinarith only [mul_pos (show 0 < 1-x by linarith [hx.2]) dpos]
  have start : 0 < J F L 0 := by simp [J,h.at_zero,h.first,hb]
  obtain ⟨s,hs,hs0⟩ := intermediate_value_Icc' h.length_pos.le cJ
    (show (0:ℝ) ∈ Icc (J F L L) (J F L 0) from ⟨hend.le,start.le⟩)
  have hs' : s ∈ Ioo 0 L :=
    ⟨lt_of_le_of_ne hs.1 (fun e => start.ne' (e.symm ▸ hs0)),
     lt_of_le_of_ne hs.2 (fun e => hend.ne (e ▸ hs0))⟩
  have cH : ContinuousOn (barrier F) (Icc 0 L) :=
    (continuousOn_id.sub cF).div (continuousOn_const.sub cF)
      (fun x hx => sub_ne_zero.mpr (hden x hx).ne')
  have dH (x : ℝ) (hx : x ∈ Ioo 0 L) :
      deriv (barrier F) x = J F L x / (1-F x)^2 := by
    have d := (ders x hx).1
    rw [(barrier_derivative F x d.differentiableAt (hden x ⟨hx.1.le,hx.2.le⟩).ne).deriv]
    simp only [slopeNumerator,J,d.deriv]
  refine ⟨s,hs',hs0,?_⟩
  intro x hx hne
  rcases lt_or_gt_of_ne hne with hxs | hsx
  · have mono : StrictMonoOn (barrier F) (Icc 0 s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (cH.mono (Icc_subset_Icc le_rfl hs.2))
      intro y hy
      rw [interior_Icc] at hy
      have hm : y ∈ Ioo 0 L := ⟨hy.1,hy.2.trans_le hs.2⟩
      rw [dH y hm]
      exact div_pos (hs0 ▸ dec ⟨hm.1.le,hm.2.le⟩ hs hy.2)
        (sq_pos_of_pos (sub_pos.mpr (hden y ⟨hm.1.le,hm.2.le⟩)))
    exact mono ⟨hx.1,hxs.le⟩ ⟨hs.1,le_rfl⟩ hxs
  · have anti : StrictAntiOn (barrier F) (Icc s L) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (cH.mono (Icc_subset_Icc hs.1 le_rfl))
      intro y hy
      rw [interior_Icc] at hy
      have hm : y ∈ Ioo 0 L := ⟨hs.1.trans_lt hy.1,hy.2⟩
      rw [dH y hm]
      exact div_neg_of_neg_of_pos (hs0 ▸ dec hs ⟨hm.1.le,hm.2.le⟩ hy.1)
        (sq_pos_of_pos (sub_pos.mpr (hden y ⟨hm.1.le,hm.2.le⟩)))
    exact anti ⟨le_rfl,hs.2⟩ ⟨hsx.le,hx.2⟩ hsx

end GTAll.FixedOrder
