import GTAll.PrescribedCalculus

namespace GTAll.Prescribed
open Set

private theorem within_eq {F : ℝ → ℝ} (sm : ContDiff ℝ 3 F) {R : ℝ} (hR : 0 < R)
    (j : ℕ) (hj : j ≤ 3) : EqOn (iteratedDerivWithin j F (Icc 0 R)) (iteratedDeriv j F) (Icc 0 R) := by
  induction j with
  | zero => simp [EqOn]
  | succ j ih =>
    intro x hx
    rw [iteratedDerivWithin_succ,derivWithin_congr (ih (by omega)) (ih (by omega) hx),iteratedDeriv_succ]
    exact (sm.differentiable_iteratedDeriv j (by exact_mod_cast (show j < 3 by omega)) x).derivWithin
      (uniqueDiffOn_Icc hR x hx)

structure Barrier (β R b K : ℝ) (F : ℝ → ℝ) (s : ℝ) : Prop where
  mem : s ∈ Icc 0 β
  max : ∀ z ∈ Icc 0 β, z ≠ s → GTAll.barrier F z < GTAll.barrier F s
  nonpos : b ≤ 0 → s=0 ∧ GTAll.barrier F s=0
  positive : 0 < b → s ∈ Ioo 0 R ∧ drift F (GTAll.barrier F s) s=0 ∧
    deriv (drift F (GTAll.barrier F s)) s=0 ∧ ∀ z ∈ Icc 0 R,
      K*(z-s)^2/8 ≤ drift F (GTAll.barrier F s) z ∧ drift F (GTAll.barrier F s) z ≤ 3*K*(z-s)^2/4

/-- Deterministic comparison from the local fold to the accessible interval.
    In the positive case the errors retain b even when b tends to zero very rapidly. -/
theorem accessible_barrier {F : ℝ → ℝ} {β R b K M m : ℝ}
    (sm : ContDiff ℝ 3 F) (f0 : F 0=0) (f1 : deriv F 0=1-b) (f2 : iteratedDeriv 2 F 0=K)
    (f3 : ∀ z ∈ Icc 0 R, |iteratedDeriv 3 F z| ≤ M) (M0 : 0 ≤ M)
    (fcur : ∀ z ∈ Icc 0 R, iteratedDeriv 2 F z ∈ Icc (K/2) (3*K/2))
    (hR : 0 < R) (hR1 : R ≤ 1/2) (inside : R ≤ β)
    (frange : ∀ z ∈ Icc 0 β, F z ∈ Ico 0 1) (hK : 0 < K) (hm : 0 < m)
    (tail : ∀ z ∈ Icc R β, m ≤ F z-z) (hb1 : b < 1)
    (domain : 2*(b/K) < R) (small : (b/K)+(M*(b/K)/K) < 1/20000) :
    ∃ s, Barrier β R b K F s ∧ (0 < b →
      |s/(b/K)-1| ≤ 9000*((b/K)+M*(b/K)/K) ∧
      |GTAll.barrier F s/(b^2/(2*K))-1| ≤ 9000*((b/K)+M*(b/K)/K)) := by
  let H := GTAll.barrier F
  have neg (z : ℝ) (hz : z ∈ Icc 0 β) (hh : 0 < F z-z) : H z < 0 :=
    div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr (frange z hz).2)
  have H0 : H 0=0 := by simp [H,GTAll.barrier,f0]
  rcases le_or_gt b 0 with hb | hb
  · refine ⟨0,⟨⟨le_rfl,hR.le.trans inside⟩,?_,fun _ => ⟨rfl,H0⟩,fun hb' => (not_lt_of_ge hb hb').elim⟩,
      fun hb' => (not_lt_of_ge hb hb').elim⟩
    intro z hz hn
    change H z < H 0
    rw [H0]; apply neg z hz
    rcases le_total z R with h | h
    · have a := early_drift sm f0 f1 hK hR.le fcur z ⟨hz.1,h⟩ (by simpa [max_eq_right hb] using hz.1)
      exact lt_of_lt_of_le (by have := sq_pos_of_ne_zero hn; positivity) a
    · exact hm.trans_le (tail z ⟨h,hz.2⟩)
  · let r := b/K
    let e := M*r/K
    have hr : 0 < r := div_pos hb hK
    have he : 0 ≤ e := div_nonneg (mul_nonneg M0 hr.le) hK.le
    have len : 0 < 2*r := by positivity
    have incl : Icc 0 (2*r) ⊆ Icc 0 R := Icc_subset_Icc le_rfl domain.le
    have j : FixedOrder.Jet 0 (2*r) b K M F := by
      refine ⟨len,sm.contDiffOn,f0,?_,?_,?_,?_⟩
      · rw [within_eq sm len 1 (by decide) ⟨le_rfl,len.le⟩,iteratedDeriv_one,f1]
      · omega
      · exact (within_eq sm len 2 (by decide) ⟨le_rfl,len.le⟩).trans f2
      · intro z hz; rw [within_eq sm len 3 (by decide) hz]; exact f3 z (incl hz)
    have re : K*r^1=(1:ℕ).factorial*b := by dsimp [r]; field_simp
    have me : M*r=e*K := by dsimp [e]; field_simp
    change r+e < 1/20000 at small
    obtain ⟨s,pk⟩ := FixedOrder.quantitative_fold j (by norm_num) hb hb1 hK hr he re me
      (by linarith) (by linarith) (by norm_num [FixedOrder.cap]; linarith)
      (by norm_num [FixedOrder.errorConst,FixedOrder.cap]; linarith)
      (by norm_num [FixedOrder.errorConst,FixedOrder.cap]; linarith)
    have si := pk.interior
    have siR : s ∈ Ioo 0 R := ⟨si.1,si.2.trans domain⟩
    have sb : s ∈ Icc 0 β := ⟨si.1.le,siR.2.le.trans inside⟩
    have fs := frange s sb
    have sf : Differentiable ℝ F := sm.differentiable (by norm_num)
    have hd := barrier_derivative F s (sf s) fs.2.ne
    have peakLocal : IsLocalMax H s := by
      apply Filter.mem_of_superset (Icc_mem_nhds si.1 si.2)
      intro x hx
      change H x ≤ H s
      rcases eq_or_ne x s with rfl|hn
      · exact le_rfl
      · exact (pk.maximum x hx hn).le
    have numer : slopeNumerator F s = 0 :=
      (div_eq_zero_iff.mp (peakLocal.hasDerivAt_eq_zero hd)).resolve_right
        (pow_ne_zero 2 (sub_ne_zero.mpr fs.2.ne'))
    have dh : HasDerivAt (drift F (H s)) 0 s := by
      have h := ((hasDerivAt_const s (H s)).add ((sf s).hasDerivAt.const_mul (1-H s))).sub (hasDerivAt_id s)
      convert h using 1
      dsimp [H,GTAll.barrier]; unfold slopeNumerator at numer
      field_simp [sub_ne_zero.mpr fs.2.ne']; nlinarith only [numer]
    have zero : drift F (H s) s=0 := by rw [drift_factor F _ _ fs.2.ne,sub_self,mul_zero]
    have Hpos : 0 < H s := H0 ▸ pk.maximum 0 ⟨le_rfl,len.le⟩ si.1.ne
    have Hle : H s ≤ 1/2 := by
      apply (div_le_iff₀ (sub_pos.mpr fs.2)).mpr
      linarith [siR.2,fs.1]
    have jdec : StrictAntiOn (slopeNumerator F) (Icc 0 R) := by
      have d1 (x : ℝ) : DifferentiableAt ℝ (deriv F) x := by
        simpa only [iteratedDeriv_one] using sm.differentiable_iteratedDeriv 1 (by norm_num) x
      have dJ (x : ℝ) := slope_derivative F x (sf x) (d1 x)
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun x _ => (dJ x).continuousAt.continuousWithinAt)
      intro x hx; rw [interior_Icc] at hx
      rw [(dJ x).deriv]
      have cur := (fcur x ⟨hx.1.le,hx.2.le⟩).1
      rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one] at cur
      exact mul_neg_of_neg_of_pos (by linarith [hx.2]) (by linarith)
    have right : StrictAntiOn H (Icc s R) := by
      have db (x : ℝ) (hx : x ∈ Icc s R) := barrier_derivative F x (sf x)
        (frange x ⟨si.1.le.trans hx.1,hx.2.trans inside⟩).2.ne
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun x hx => (db x hx).continuousAt.continuousWithinAt)
      intro x hx; rw [interior_Icc] at hx
      rw [(db x ⟨hx.1.le,hx.2.le⟩).deriv]
      apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (sub_pos.mpr
        (frange x ⟨si.1.le.trans hx.1.le,hx.2.le.trans inside⟩).2))
      exact numer ▸ jdec ⟨si.1.le,siR.2.le⟩ ⟨si.1.le.trans hx.1.le,hx.2.le⟩ hx.1
    refine ⟨s,⟨sb,?_,fun hn => (not_le_of_gt hb hn).elim,fun _ => ⟨siR,zero,dh.deriv,?_⟩⟩,fun _ => ?_⟩
    · intro x hx hne
      rcases le_total x (2*r) with a | a
      · exact pk.maximum x ⟨hx.1,a⟩ hne
      rcases le_total x R with h | h
      · exact right ⟨le_rfl,siR.2.le⟩ ⟨si.2.le.trans a,h⟩ (si.2.trans_le a)
      · exact (neg x hx (hm.trans_le (tail x ⟨h,hx.2⟩))).trans Hpos
    · intro z hz
      have sand := taylor_sandwich sm ⟨si.1.le,siR.2.le⟩ hz fcur
      have ident : drift F (H s) z = (1-H s)*(F z-F s-deriv F s*(z-s)) := by
        have stat := numer; unfold slopeNumerator at stat
        have lin : (1-H s)*deriv F s=1 := by
          dsimp [H,GTAll.barrier]; field_simp [sub_ne_zero.mpr fs.2.ne']; nlinarith only [stat]
        unfold drift at zero ⊢
        nlinarith only [zero,congrArg (· * (z-s)) lin]
      rw [ident]
      constructor
      · nlinarith only [mul_le_mul (show 1/2 ≤ 1-H s by linarith) sand.1 (by positivity)
          (show 0 ≤ 1-H s by linarith)]
      · nlinarith only [mul_le_mul (show 1-H s ≤ 1 by linarith) sand.2
          ((by positivity : 0 ≤ K/2*(z-s)^2/2).trans sand.1) zero_le_one]
    · have l := pk.location; have v := pk.height
      norm_num [FixedOrder.errorConst,FixedOrder.cap,FixedOrder.heightFrac] at l v
      refine ⟨l,?_⟩
      convert v using 3; dsimp [r]; ring

end GTAll.Prescribed
