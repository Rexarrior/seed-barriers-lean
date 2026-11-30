import GTAll.CubicDrift

namespace GTAll.CubicFold
open Set

private theorem rolle_between {A R a b : ℝ} {g g' : ℝ → ℝ} (ha : a ∈ Ioo A R) (hb : b ∈ Ioo A R)
    (hne : a ≠ b) (hg : ∀ y ∈ Ioo A R, HasDerivAt g (g' y) y) (he : g a=g b) :
    ∃ y ∈ Ioo (min a b) (max a b), g' y = 0 := by
  have aux {x z : ℝ} (hx : x ∈ Ioo A R) (hz : z ∈ Ioo A R)
      (hxz : x < z) (eq : g x=g z) : ∃ y ∈ Ioo x z, g' y=0 :=
    exists_hasDerivAt_eq_zero hxz (fun y hy =>
      (hg y ⟨hx.1.trans_le hy.1,hy.2.trans_lt hz.2⟩).continuousAt.continuousWithinAt) eq
      (fun y hy => hg y ⟨hx.1.trans hy.1,hy.2.trans hz.2⟩)
  rcases lt_or_gt_of_ne hne with h | h
  · simpa only [min_eq_left h.le,max_eq_right h.le] using aux ha hb h he
  · simpa only [min_eq_right h.le,max_eq_left h.le] using aux hb ha h he.symm

/-- Two-sided order-two Lagrange formula for functions with specified
    first and second derivatives on any open interval. -/
theorem tangent_open {F F₁ F₂ : ℝ → ℝ} {A R s z : ℝ}
    (d₁ : ∀ x ∈ Ioo A R, HasDerivAt F (F₁ x) x)
    (d₂ : ∀ x ∈ Ioo A R, HasDerivAt F₁ (F₂ x) x)
    (hs : s ∈ Ioo A R) (hz : z ∈ Ioo A R) (hsz : s ≠ z) :
    ∃ y ∈ Ioo (min s z) (max s z), F z-F s-F₁ s*(z-s) = F₂ y*(z-s)^2/2 := by
  let t := (F z-F s-F₁ s*(z-s))/(z-s)^2
  let G (x : ℝ) := F x-F s-F₁ s*(x-s)-t*(x-s)^2
  let G₁ (x : ℝ) := F₁ x-F₁ s-2*t*(x-s)
  let G₂ (x : ℝ) := F₂ x-2*t
  have g1 (x : ℝ) (hx : x ∈ Ioo A R) : HasDerivAt G (G₁ x) x := by
    have dF := d₁ x hx
    have dx := (hasDerivAt_id x).sub_const s
    convert ((dF.sub_const (F s)).sub (dx.const_mul (F₁ s))).sub ((dx.pow 2).const_mul t) using 1
    dsimp [G₁]; ring
  have g2 (x : ℝ) (hx : x ∈ Ioo A R) : HasDerivAt G₁ (G₂ x) x := by
    have dx := (hasDerivAt_id x).sub_const s
    convert ((d₂ x hx).sub_const (F₁ s)).sub (dx.const_mul (2*t)) using 1
    dsimp [G₂]; ring
  have eq : G s=G z := by dsimp [G,t]; field_simp [sub_ne_zero.mpr hsz.symm]
  obtain ⟨x,hx,hx0⟩ := rolle_between hs hz hsz g1 eq
  have hxI : x ∈ Ioo A R :=
    ⟨(lt_min hs.1 hz.1).trans hx.1,hx.2.trans (max_lt hs.2 hz.2)⟩
  have hsx : s ≠ x := by
    rcases le_total s z with h | h
    · simpa only [min_eq_left h] using hx.1.ne
    · simpa only [max_eq_left h] using hx.2.ne'
  obtain ⟨y,hy,hy0⟩ := rolle_between hs hxI hsx g2 (by simpa [G₁] using hx0.symm)
  have hyI : y ∈ Ioo (min s z) (max s z) :=
    ⟨(le_min (min_le_left _ _) hx.1.le).trans_lt hy.1,hy.2.trans_le (max_le (le_max_left _ _) hx.2.le)⟩
  refine ⟨y,hyI,?_⟩
  change F₂ y-2*((F z-F s-F₁ s*(z-s))/(z-s)^2) = 0 at hy0
  field_simp [sub_ne_zero.mpr hsz.symm] at hy0
  linarith only [hy0]

/-- Two-sided Lagrange remainder at an arbitrary interior center. The point y
    belongs to the open segment for either sign of the displacement. -/
theorem tangent_remainder {T d B K L C : ℝ} {F : ℝ → ℝ} (h : Data T d B K L C F)
    {s z : ℝ} (hs : s ∈ Ioo 0 (T/d^2)) (hz : z ∈ Ioo 0 (T/d^2)) (hsz : s ≠ z) :
    ∃ y ∈ Ioo (min s z) (max s z),
      F z-F s-der 1 T d F s*(z-s) = der 2 T d F y*(z-s)^2/2 := by
  have derAt (n : ℕ) (hn : n < 4) {x : ℝ} (hx : x ∈ Ioo 0 (T/d^2)) :=
    (within_derivative h n hn (show x ∈ I T d from ⟨hx.1.le,hx.2.le⟩)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  apply tangent_open (F₁ := der 1 T d F) (F₂ := der 2 T d F) _ _ hs hz hsz
  · intro x hx
    simpa only [der,iteratedDerivWithin_zero] using derAt 0 (by decide) hx
  · exact fun _ hx => derAt 1 (by decide) hx

noncomputable def width (T d : ℝ) (F : ℝ → ℝ) (s u : ℝ) :=
  Real.sqrt (2*(1-F s)*|u|/((1-barrier F s)*der 2 T d F s))

/-- Exact drift identity at a displaced point, retaining both the perturbed
    constant term and the exact local curvature in the width. -/
theorem split_identity {T d B K L C s u k z : ℝ} {F : ℝ → ℝ} (h : Data T d B K L C F)
    (hs : s ∈ Ioo 0 (T/d^2)) (hz : z ∈ Ioo 0 (T/d^2)) (hne : s ≠ z)
    (hj : J T d F s=0) (hf : F s < 1) (ha : barrier F s < 1) (hc : 0 < der 2 T d F s)
    (hu : u < 0) (he : (z-s)^2=k^2*(width T d F s u)^2) :
    ∃ y ∈ Ioo (min s z) (max s z), drift F (barrier F s+u) z/((1-F s)*|u|) =
      k^2*(der 2 T d F y/der 2 T d F s) - (1-F z)/(1-F s) := by
  obtain ⟨y,hy,hh⟩ := tangent_remainder h hs hz hne
  refine ⟨y,hy,?_⟩
  have wu : 0 < |u| := abs_pos.mpr hu.ne
  have sq : (width T d F s u)^2 = 2*(1-F s)*|u|/((1-barrier F s)*der 2 T d F s) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_pos.mpr hf).le) wu.le) (mul_nonneg (sub_pos.mpr ha).le hc.le))
  obtain ⟨_,h0,h1,_⟩ := double_zero h ⟨hs.1.le,hs.2.le⟩
    (by
      have : s-F s < 1-F s := (div_lt_one (sub_pos.mpr hf)).mp ha
      linarith) hf hj hc
  rw [(drift_jet h ⟨hs.1.le,hs.2.le⟩ (barrier F s)).1] at h1
  have linear : drift F (barrier F s+u) z =
      u*(1-F z)+(1-barrier F s)*(F z-F s-der 1 T d F s*(z-s)) := by
    unfold drift at h0 ⊢
    nlinarith only [h0,congrArg (· * (z-s)) h1]
  rw [linear,hh,he,sq]
  have hneg : u = -|u| := by rw [abs_of_neg hu,neg_neg]
  conv_lhs => lhs; lhs; lhs; rw [hneg]
  field_simp [wu.ne',hc.ne',sub_ne_zero.mpr hf.ne',sub_ne_zero.mpr ha.ne']
  ring

end GTAll.CubicFold
