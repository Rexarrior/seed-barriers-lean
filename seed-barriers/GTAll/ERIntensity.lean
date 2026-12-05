import GTAll.ERPoissonTaylor
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace GTAll.ERCenter

open Set Filter GTAll.Rows

noncomputable def numerator (v : ℝ) (g : ℕ → ℝ) (x : ℝ) :=
  v*(1-response g x)-(1-v*x)*response (delta g) x
noncomputable def seedHeight (v : ℝ) (g : ℕ → ℝ) (x : ℝ) :=
  (v*x-response g x)/(1-response g x)

theorem intensity_derivatives {g : ℕ → ℝ} {C : ℝ} (hg : ∀ k,|g k|≤C) (v x : ℝ) :
    HasDerivAt (numerator v g) (-(1-v*x)*response (delta (delta g)) x) x ∧
    (response g x≠1 → HasDerivAt (seedHeight v g) (numerator v g x/(1-response g x)^2) x) := by
  have d0 := response_deriv hg x
  have d1 := response_deriv (GTAll.Prescribed.abs_delta hg 1) x
  have d2 := (hasDerivAt_id x).const_mul v
  have c := hasDerivAt_const x (1:ℝ)
  constructor
  · convert (((c.sub d0).const_mul v).sub ((c.sub d2).mul d1)) using 1
    simp [id]; ring
  · intro h
    convert (d2.sub d0).div (c.sub d0) (sub_ne_zero.mpr h.symm) using 1
    simp only [numerator,id,zero_sub,mul_one]; ring

private theorem lip_zero {g : ℕ → ℝ} {C D : ℝ} (hg : ∀ k,|g k|≤C)
    (hd : ∀ k,|delta g k|≤D) {x : ℝ} (hx : 0≤x) : |response g x-g 0|≤D*x := by
  have m := norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=x)
    (fun y _ => (response_deriv hg y).hasDerivWithinAt) (C:=D)
    (fun y hy => (abs_le.mpr (response_range (fun k => (abs_le.mp (hd k)).1)
      (fun k => (abs_le.mp (hd k)).2) hy.1))) x (right_mem_Icc.mpr hx)
  simpa [response_zero,Real.norm_eq_abs] using m

structure IntensityGeometry (L v q : ℝ) (g : ℕ → ℝ) : Prop where
  positive : 0<L*v^2
  den : ∀ x∈Icc 0 (L*v^2), response g x∈Icc 0 (1/2)
  numBound : ∀ x∈Icc 0 (L*v^2),
    HasDerivAt (numerator v g) (-(1-v*x)*response (delta (delta g)) x) x ∧
    -(1-v*x)*response (delta (delta g)) x∈Icc (-4) (-q/8)
  heightDeriv : ∀ x∈Icc 0 (L*v^2),HasDerivAt (seedHeight v g)
    (numerator v g x/(1-response g x)^2) x

theorem intensity_geometry (c q L : ℝ) (hc : 0<c) (hq : 0<q) (hL : 0<L) :
    ∀ᶠ d : ℝ in atTop, ∀ g : ℕ → ℝ, ThresholdLaw c q d g →
      IntensityGeometry L (1/d) q g := by
  filter_upwards [eventually_ge_atTop (1:ℝ),inverse_small 1 1 (by decide) _ (half_pos hq),
    inverse_small (2*L) 2 (by decide) (1/2) (by norm_num),
    inverse_small L 3 (by decide) (1/2) (by norm_num),
    inverse_small (8*L) 2 (by decide) (q/4) (by positivity)] with d d1 qs a b z
  intro g law
  have dp : 0<d := by linarith
  let v := 1/d
  have pos : 0<v := by dsimp [v]; positivity
  have hg (k : ℕ) : |g k|≤1 := by rw [abs_of_nonneg (law.support k).1]; exact (law.support k).2
  have h1 (k : ℕ) : |delta g k|≤2 := by simpa using GTAll.Prescribed.abs_delta hg 1 k
  have h2 (k : ℕ) : |delta (delta g) k|≤4 := by convert GTAll.Prescribed.abs_delta hg 2 k using 1; norm_num
  have h3 (k : ℕ) : |delta (delta (delta g)) k|≤8 := by convert GTAll.Prescribed.abs_delta hg 3 k using 1; norm_num
  have q0 := (coefficient_range law hc dp (by simpa using qs.le)).1
  have den (x : ℝ) (hx : x∈Icc 0 (L*v^2)) : response g x∈Icc 0 (1/2) := by
    have ab := lip_zero hg h1 hx.1
    rw [law.zero,sub_zero] at ab
    have u := mul_le_mul_of_nonneg_left hx.2 (by norm_num : (0:ℝ)≤2)
    have u' : 2*(L*v^2)=2*L/d^2 := by dsimp [v]; ring
    rw [u'] at u
    exact ⟨(response_range (fun j => (law.support j).1) (fun j => (law.support j).2) hx.1).1,
      (le_abs_self _).trans (ab.trans (u.trans a.le))⟩
  refine ⟨mul_pos hL (sq_pos_of_pos pos),den,?_,?_⟩
  · intro x hx
    have d0 := (intensity_derivatives hg v x).1
    have bd := lip_zero h2 h3 hx.1
    have u := mul_le_mul_of_nonneg_left hx.2 (by norm_num : (0:ℝ)≤8)
    have u' : 8*(L*v^2)=8*L/d^2 := by dsimp [v]; ring
    rw [u'] at u
    have low : q/4≤response (delta (delta g)) x := by
      change |response (delta (delta g)) x-s g|≤_ at bd
      linarith only [(abs_le.mp bd).1,q0,u,z]
    have up := (response_range (fun k => (abs_le.mp (h2 k)).1) (fun k => (abs_le.mp (h2 k)).2) hx.1).2
    have mul := mul_le_mul_of_nonneg_left hx.2 pos.le
    have mul' : v*(L*v^2)=L/d^3 := by dsimp [v]; ring
    rw [mul'] at mul
    have fac : 1/2≤1-v*x := by linarith only [mul,b]
    have small : 1-v*x≤1 := by linarith only [mul_nonneg pos.le hx.1]
    have lower := mul_le_mul fac low (by positivity : (0:ℝ)≤q/4) (by linarith : (0:ℝ)≤1-v*x)
    have upper := mul_le_mul small up ((by positivity : (0:ℝ)≤q/4).trans low) zero_le_one
    exact ⟨d0,by constructor <;> nlinarith only [lower,upper]⟩
  · intro x hx; exact (intensity_derivatives hg v x).2 (by linarith [(den x hx).2])

end GTAll.ERCenter
