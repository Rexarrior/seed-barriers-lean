import GTAll.PrescribedWindowMovingCDF
import Mathlib.Probability.CDF

namespace GTAll.GaussianLimit
open Filter Topology Set MeasureTheory ProbabilityTheory
open Classical

private theorem uniform_bounded_cut (F : ℕ → ℝ → ℝ) (mono : ∀ n,Monotone (F n))
    (fixed : ∀ y,Tendsto (fun n => F n y) atTop (𝓝 (standardCDF y))) {X e : ℝ} (ep : 0<e) :
    ∀ᶠ n in atTop,∀ x,|x|≤X → |F n x-standardCDF x|<e := by
  by_cases pos : 0≤X
  · let fail n := ∃ x,|x|≤X ∧ e≤|F n x-standardCDF x|
    let y n := if h : fail n then h.choose else 0
    have bounded : ∀ n,|y n|≤X := by
      intro n
      by_cases h : fail n
      · simpa only [y,dif_pos h] using h.choose_spec.1
      · simpa only [y,dif_neg h,abs_zero] using pos
    have lim := bounded_moving_gaussian_cut F mono fixed y X (.of_forall bounded)
    have small := (Metric.tendsto_nhds.mp lim) e ep
    filter_upwards [small] with n hn
    intro x hx
    apply lt_of_not_ge
    intro hj
    have bad : fail n := ⟨x,hx,hj⟩
    have big := bad.choose_spec.2
    change dist (F n (y n)-standardCDF (y n)) 0<e at hn
    rw [Real.dist_eq,sub_zero,show y n=bad.choose from dif_pos bad] at hn
    exact (not_le.mpr hn) big
  · exact .of_forall (fun _ x h => (pos ((abs_nonneg x).trans h)).elim)

/-- Gaussian approximation on bounded cuts for distributions of mass in
[0,1] extends to all real cuts with a single finite-index threshold. -/
theorem uniform_gaussian_cut (F : ℕ → ℝ → ℝ) (mono : ∀ n,Monotone (F n))
    (prob : ∀ n x,F n x∈Icc 0 1) (fixed : ∀ y,Tendsto (fun n => F n y) atTop (𝓝 (standardCDF y))) :
    ∀ e>0,∀ᶠ n in atTop,∀ x,|F n x-standardCDF x|<e := by
  intro e ep
  let G := gaussianReal 0 1
  have cdfId : (fun x : ℝ => cdf G x)=standardCDF := funext (cdf_eq_real G)
  have top := tendsto_cdf_atTop G
  have bot := tendsto_cdf_atBot G
  change Tendsto (fun x => cdf G x) atTop (𝓝 1) at top
  change Tendsto (fun x => cdf G x) atBot (𝓝 0) at bot
  rw [cdfId] at top bot
  obtain ⟨L,lo⟩ := (bot.eventually (gt_mem_nhds (half_pos ep))).exists
  obtain ⟨U,hi⟩ := (top.eventually (lt_mem_nhds (show 1-e/2<1 by linarith))).exists
  let X := max |L| |U|
  have xn : 0≤X := (abs_nonneg L).trans (le_max_left _ _)
  have gm : Monotone standardCDF := fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)
  have neg : -X≤L := by linarith only [(abs_le.mp (le_max_left |L| |U|)).1]
  have pos : U≤X := (le_abs_self _).trans (le_max_right _ _)
  have gLo := (gm neg).trans_lt lo
  have gHi := hi.trans_le (gm pos)
  filter_upwards [uniform_bounded_cut (X:=X) F mono fixed (half_pos ep)] with n small
  have l := abs_lt.mp (small (-X) (by rw [abs_neg,abs_of_nonneg xn]))
  have r := abs_lt.mp (small X (by rw [abs_of_nonneg xn]))
  intro x
  by_cases left : x < -X
  · have F0 := (prob n x).1
    have G0 : 0≤standardCDF x := measureReal_nonneg
    exact abs_lt.mpr ⟨by linarith only [F0,(gm left.le).trans_lt gLo,ep],
      by linarith only [G0,mono n left.le,l.2,gLo]⟩
  by_cases right : X < x
  · have F1 := (prob n x).2
    have G1 : standardCDF x≤1 := measureReal_le_one
    exact abs_lt.mpr ⟨by linarith only [G1,mono n right.le,r.1,gHi],
      by linarith only [F1,gHi.trans_le (gm right.le),ep]⟩
  exact (small x (abs_le.mpr ⟨le_of_not_gt left,le_of_not_gt right⟩)).trans (by linarith)

/-- Uniformity over every genuine integer seed budget follows from convergence
at each fixed cut for the monotone response at the clipped exact floor. No
lower bound on either tail probability is required. -/
theorem uniform_integer_budgets (f : ∀ n,Fin (n+1) → ℝ) (mean width : ℕ → ℝ)
    (wp : ∀ᶠ n in atTop,0<width n) (mono : ∀ n,Monotone (f n)) (prob : ∀ n a,f n a∈Icc 0 1)
    (atCut : ∀ x,Tendsto (fun n => f n ⟨min ⌊mean n+x*width n⌋₊ n,Nat.lt_succ_of_le (min_le_right ..)⟩)
       atTop (𝓝 (standardCDF x))) :
    ∀ e>0,∀ᶠ n in atTop,∀ a : Fin (n+1),|f n a-standardCDF ((a.val-mean n)/width n)|<e := by
  let k (n : ℕ) (x : ℝ) : Fin (n+1) := ⟨min ⌊mean n+x*max (width n) 0⌋₊ n,Nat.lt_succ_of_le (min_le_right ..)⟩
  have m (n : ℕ) : Monotone (k n) := fun x y h => min_le_min_right _ (Nat.floor_mono
    (add_le_add_left (mul_le_mul_of_nonneg_right h (le_max_right (width n) 0)) _))
  have cut (x : ℝ) : Tendsto (fun n => f n (k n x)) atTop (𝓝 (standardCDF x)) := by
    apply (atCut x).congr'
    filter_upwards [wp] with n p
    simp only [k,max_eq_left p.le]
  intro e ep
  filter_upwards [uniform_gaussian_cut (fun n x => f n (k n x)) (fun n => (mono n).comp (m n)) (fun n x => prob n _) cut e ep,wp] with n h p
  intro a
  let x := ((a.val:ℝ)-mean n)/width n
  have eq : k n x=a := by
    apply Fin.ext
    have id : mean n+x*width n=a.val := by dsimp [x]; rw [div_mul_cancel₀ _ p.ne']; ring
    simp [k,max_eq_left p.le,id,min_eq_left (Nat.le_of_lt_succ a.isLt)]
  simpa only [eq] using h x

end GTAll.GaussianLimit
