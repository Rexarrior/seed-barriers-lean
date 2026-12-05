import GTAll.QuadraticPredictionModelCounterexample
namespace GTAll.CubicPassage
open Filter Set MeasureTheory GTAll.CubicFold

/-- Positive slope deficit and positive curvature on actual ER response laws
do not by themselves imply either asymptotic equivalent in the introduction.
The two scaled quadratic predictions are exactly 1 and 1/2 here. -/
theorem er_signs_alone_do_not_locate_the_peak :
    ∀ᶠ (d : ℝ) in atTop,
      let F := counterResponse d
      let b := 1-deriv F 0
      let k := iteratedDeriv 2 F 0
      IsProbabilityMeasure (counterThreshold d) ∧ 0<b ∧ 0<k ∧
      d^2*(b/k)=1 ∧ d^3*(b^2/(2*k))=1/2 ∧
      ∃ z, Peak 10 d 1 1 (counterThird d) F z ∧ d^2*z<91/100 ∧
        d^3*barrier F z<99/200 := by
  let box0 := box 1 1 1 (1/2) 1
  have inb {l : ℝ} (h : l∈Icc (1/2:ℝ) 1) : ((1:ℝ),(1:ℝ),l)∈box0 :=
    ⟨⟨le_rfl,le_rfl⟩,⟨by norm_num,le_rfl⟩,h⟩
  have endpoint (p) (hp : p∈box0) : Q p.1 p.2.1 p.2.2 10 < -1 := by
    rcases hp with ⟨hb,hk,hl⟩
    dsimp [Q]
    linarith only [hb.2,hk.1,hl.1]
  obtain ⟨c,M,_,mp,allCenters⟩ := uniform_centers 1 1 1 (1/2) 1 10 16 (by norm_num)
    (by norm_num) (by norm_num) ⟨_,inb (l:=1) ⟨by norm_num,le_rfl⟩⟩ endpoint
  have ev := allCenters (l:=atTop) id (fun _ => 1) (fun _ => 1) counterThird counterResponse tendsto_id
    (by filter_upwards [eventually_ge_atTop (16:ℝ)] with d hd
        have data := quadratic_sign_counterexample_data hd
        exact ⟨inb data.2.2.2.1,data.2.2.2.2⟩)
  filter_upwards [ev,eventually_ge_atTop (16:ℝ),eventually_gt_atTop (1000*M)] with d ed hd large
  obtain ⟨z,hz⟩ := ed
  obtain ⟨prob,slope,curv,band,_⟩ := quadratic_sign_counterexample_data hd
  have dp : 0<d := by linarith only [hd]
  let l := counterThird d
  have lp : 0<l := by linarith only [band.1]
  obtain ⟨sp,_,_,_,den,_,_,_,factor,_⟩ := geometry (B:=1) (K:=1) (L:=l) (T:=10)
    (by norm_num) lp (by norm_num) (endpoint _ (inb band))
  let s := S 1 1 l
  have root_lo : 1/2≤s := by
    by_contra! bad
    have neg := mul_neg_of_neg_of_pos (sub_neg.mpr bad) (show 0<1+D 1 1 l+l*(1/2) by linarith only [den,lp])
    have f := factor (1/2)
    dsimp only [s] at neg
    unfold Q at f
    linarith only [neg,f,band.2]
  have root_hi : s≤9/10 := by
    by_contra! bad
    have pos := mul_pos (sub_pos.mpr bad) (show 0<1+D 1 1 l+l*(9/10) by linarith only [den,lp])
    have f := factor (9/10)
    dsimp only [s] at pos
    unfold Q at f
    linarith only [pos,f,band.1]
  have cube := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) root_lo 3
  have vol := mul_le_mul band.1 cube (by norm_num : (0:ℝ)≤(1/2:ℝ)^3) lp.le
  have height : A 1 1 l≤1/2-1/96 := by
    change 1*s-1*s^2/2-l*s^3/6≤_
    nlinarith only [vol,sq_nonneg (s-1)]
  have err : M/d<1/1000 := (div_lt_iff₀ dp).mpr (by linarith only [large])
  have cx := (le_abs_self _).trans hz.center_error
  have cy := (le_abs_self _).trans hz.height_error
  change d^2*z-s≤M/d at cx
  change d^3*barrier (counterResponse d) z-A 1 1 l≤M/d at cy
  dsimp only
  rw [slope,curv]
  refine ⟨prob,by positivity,dp,?_,?_,z,hz.peak,?_,?_⟩
  · field_simp;ring
  · field_simp;ring
  · linarith only [root_hi,cx,err]
  · linarith only [height,cy,err]
end GTAll.CubicPassage
