import GTAll.FixedOrderConclusion

namespace GTAll.FixedOrder
open Set Filter
open scoped Topology

noncomputable def derivativeSup (k : ℕ) (F : ℝ → ℝ) (L : ℝ) :=
  sSup ((fun z => |iteratedDerivWithin (k+3) F (Icc 0 L) z|) '' Icc 0 L)

theorem derivative_le_sup {k : ℕ} {F : ℝ → ℝ} {L z : ℝ} (hL : 0 < L)
    (hs : ContDiffOn ℝ ((k+3 : ℕ) : WithTop ℕ∞) F (Icc 0 L)) (hz : z ∈ Icc 0 L) :
    |iteratedDerivWithin (k+3) F (Icc 0 L) z| ≤ derivativeSup k F L := by
  have hd := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (uniqueDiffOn_Icc hL)).mp hs
  exact le_csSup (isCompact_Icc.bddAbove_image ((hd.1 (k+3) le_rfl).abs)) (mem_image_of_mem _ hz)

/-- The hypotheses of cubic.tex for a single response, with one-sided derivatives
    throughout the closed interval. Monotonicity is allowed and is unnecessary for
    the conclusion once these Taylor coefficients and smoothness are available. -/
structure PaperData (k : ℕ) (T b f : ℝ) (F : ℝ → ℝ) : Prop where
  b_pos : 0 < b
  b_lt_one : b < 1
  f_pos : 0 < f
  smooth : ContDiffOn ℝ ((k+3 : ℕ) : WithTop ℕ∞) F (Icc 0 (T*radius k b f))
  monotone : MonotoneOn F (Icc 0 (T*radius k b f))
  at_zero : F 0 = 0
  first : iteratedDerivWithin 1 F (Icc 0 (T*radius k b f)) 0 = 1-b
  vanish : ∀ j : ℕ, 2 ≤ j → j < k+2 → iteratedDerivWithin j F (Icc 0 (T*radius k b f)) 0 = 0
  leading : iteratedDerivWithin (k+2) F (Icc 0 (T*radius k b f)) 0 = f

noncomputable def epsilon (k : ℕ) (T b f : ℝ) (F : ℝ → ℝ) :=
  radius k b f / f * derivativeSup k F (T*radius k b f)

/-- Theorem thm:fixed-order with m = k+2. A single explicit relative error
    constant works for every sequence with these k,T. The eventual conclusion
    includes a strict global maximum and the two uniform seed-drift margins. -/
theorem fixed_order {ι : Type*} {l : Filter ι} (k : ℕ) (T : ℝ) (hT : 1 < T)
    (b f : ι → ℝ) (F : ι → ℝ → ℝ)
    (data : ∀ᶠ n in l, PaperData k T (b n) (f n) (F n))
    (limit : Tendsto (fun n => radius k (b n) (f n) + epsilon k T (b n) (f n) (F n)) l (𝓝 0)) :
    ∀ᶠ n in l, ∃ s, Conclusion k T (radius k (b n) (f n))
      (epsilon k T (b n) (f n) (F n)) (b n) (2*errorConst k T) (F n) s := by
  let δ := fun n => radius k (b n) (f n) + epsilon k T (b n) (f n) (F n)
  have small (a c : ℝ) (hc : 0 < c) : ∀ᶠ n in l, a*δ n < c := by
    have ht : Tendsto (fun n => a*δ n) l (𝓝 0) := by simpa only [mul_zero] using limit.const_mul a
    exact ht.eventually_lt_const hc
  have hpow := hT.trans_le (le_self_pow₀ hT.le (Nat.succ_ne_zero k))
  filter_upwards [data,limit.eventually_lt_const zero_lt_one,small T 1 zero_lt_one,
    small (3*cap k T) (1/2) (by norm_num),
    small (errorConst k T) (T^(k+1)-1) (sub_pos.mpr hpow),
    small (errorConst k T) (1/4) (by norm_num)] with n hd hs ht hU hgap hh
  obtain ⟨hr,hp⟩ := radius_spec k hd.b_pos hd.f_pos
  let r := radius k (b n) (f n)
  have hL : 0 < T*r := mul_pos (by linarith) hr
  have hj : Jet k (T*r) (b n) (f n) (derivativeSup k (F n) (T*r)) (F n) :=
    ⟨hL,hd.smooth,hd.at_zero,hd.first,hd.vanish,hd.leading,fun _ => derivative_le_sup hL hd.smooth⟩
  have hM := (abs_nonneg _).trans (hj.remainder 0 ⟨le_rfl,hL.le⟩)
  have he : 0 ≤ epsilon k T (b n) (f n) (F n) := mul_nonneg (div_nonneg hr.le hd.f_pos.le) hM
  have rel : derivativeSup k (F n) (T*r)*r = epsilon k T (b n) (f n) (F n)*f n := by
    dsimp only [r,epsilon]
    field_simp [hd.f_pos.ne']; ring
  exact quantitative_fold hj hT hd.b_pos hd.b_lt_one hd.f_pos hr he hp rel hs ht hU hgap hh

end GTAll.FixedOrder
