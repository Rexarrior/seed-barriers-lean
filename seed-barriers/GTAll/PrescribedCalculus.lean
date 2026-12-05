import GTAll.CubicTangent
import GTAll.FixedOrderConclusion

namespace GTAll.Prescribed
open Set

private theorem jetAt {F : ℝ → ℝ} (sm : ContDiff ℝ 3 F) (j : ℕ) (hj : j < 3) (x : ℝ) :
    HasDerivAt (iteratedDeriv j F) (iteratedDeriv (j+1) F x) x := by
  rw [iteratedDeriv_succ]
  exact (sm.differentiable_iteratedDeriv j (by exact_mod_cast hj) x).hasDerivAt

theorem curvature_lipschitz {F : ℝ → ℝ} {K M : ℝ} (sm : ContDiff ℝ 3 F)
    (hK : iteratedDeriv 2 F 0=K) (hM : ∀ z ∈ Icc 0 1, |iteratedDeriv 3 F z| ≤ M) :
    ∀ z ∈ Icc 0 1, |iteratedDeriv 2 F z-K| ≤ M*z := by
  intro z hz
  have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (jetAt sm 2 (by decide) x).hasDerivWithinAt)
    (fun x hx => (hM x hx : _)) (show 0 ∈ Icc (0:ℝ) 1 by norm_num) hz
  simpa only [hK,Real.norm_eq_abs,sub_zero,abs_of_nonneg hz.1] using hh

theorem curvature_strip {F : ℝ → ℝ} {K d q : ℝ} (dp : 0 < d)
    (low : q*d^2/32 ≤ K) (sm : ContDiff ℝ 3 F) (hK : iteratedDeriv 2 F 0=K)
    (hM : ∀ z ∈ Icc 0 1, |iteratedDeriv 3 F z| ≤ 64*d^3) {ε : ℝ}
    (small : ε ≤ q/4096) (endpt : ε/d ≤ 1) :
    ∀ z ∈ Icc 0 (ε/d), K/2 ≤ iteratedDeriv 2 F z ∧ iteratedDeriv 2 F z ≤ 3*K/2 := by
  intro z hz
  have h := abs_le.mp (curvature_lipschitz sm hK hM z ⟨hz.1,hz.2.trans endpt⟩)
  have scaled := (le_div_iff₀ dp).mp hz.2
  have major := mul_le_mul_of_nonneg_left (scaled.trans small) (sq_nonneg d)
  constructor <;> nlinarith only [h.1,h.2,major,low]

/-- A two-sided quadratic estimate on any closed subinterval, including when
    the base point is an endpoint. Here F itself is a real polynomial. -/
theorem taylor_sandwich {F : ℝ → ℝ} {R a b x z : ℝ} (sm : ContDiff ℝ 3 F)
    (hx : x ∈ Icc 0 R) (hz : z ∈ Icc 0 R)
    (hcur : ∀ t ∈ Icc 0 R, iteratedDeriv 2 F t ∈ Icc a b) :
    F z-F x-deriv F x*(z-x) ∈ Icc (a*(z-x)^2/2) (b*(z-x)^2/2) := by
  rcases eq_or_ne x z with rfl | ne
  · simp
  · have x' : x ∈ Ioo (-1:ℝ) (R+1) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have z' : z ∈ Ioo (-1:ℝ) (R+1) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
    have f1 (y : ℝ) (_ : y ∈ Ioo (-1:ℝ) (R+1)) : HasDerivAt F (deriv F y) y :=
      ((sm.differentiable (by norm_num)) y).hasDerivAt
    have f2 (y : ℝ) (_ : y ∈ Ioo (-1:ℝ) (R+1)) : HasDerivAt (deriv F) (iteratedDeriv 2 F y) y := by
      simpa only [iteratedDeriv_one] using jetAt sm 1 (by decide) y
    obtain ⟨y,hy,eq⟩ := CubicFold.tangent_open f1 f2 x' z' ne
    have yc := hcur y ⟨(le_min hx.1 hz.1).trans hy.1.le,hy.2.le.trans (max_le hx.2 hz.2)⟩
    rw [eq]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_right yc.1 (sq_nonneg (z-x))],
      by linarith only [mul_le_mul_of_nonneg_right yc.2 (sq_nonneg (z-x))]⟩

theorem early_drift {F : ℝ → ℝ} {K b R : ℝ} (sm : ContDiff ℝ 3 F) (h0 : F 0=0)
    (h1 : deriv F 0=1-b) (hK : 0 < K) (hR : 0 ≤ R)
    (hcur : ∀ t ∈ Icc 0 R, iteratedDeriv 2 F t ∈ Icc (K/2) (3*K/2)) :
    ∀ z ∈ Icc 0 R, 8*max b 0/K ≤ z → K*z^2/8 ≤ F z-z := by
  intro z hz bound
  have v := (taylor_sandwich sm (show 0 ∈ Icc 0 R from ⟨le_rfl,hR⟩) hz hcur).1
  rw [h0,h1] at v
  have h := (div_le_iff₀ hK).mp bound
  nlinarith only [v,mul_le_mul_of_nonneg_right h hz.1,mul_le_mul_of_nonneg_right (le_max_left b 0) hz.1]

end GTAll.Prescribed
