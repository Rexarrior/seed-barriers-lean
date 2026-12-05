import GTAll.CubicTaylor
import GTAll.FixedOrderPeak
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace GTAll.CubicEndpoint
open Set Filter
open scoped Topology

/-- Admissible polynomial family with bands B=1, K=0, L=2, T=2, C₄=6. -/
noncomputable def response (d z : ℝ) := (1-1/d)*z + d^3*z^3/3 - d^4*z^4/4

def interval (d : ℝ) := Set.Icc (0:ℝ) (2/d^2)

private theorem derivatives (d x : ℝ) :
    HasDerivAt (response d) ((1-1/d)+d^3*x^2-d^4*x^3) x ∧
    HasDerivAt (fun z : ℝ => (1-1/d)+d^3*z^2-d^4*z^3) (2*d^3*x-3*d^4*x^2) x ∧
    HasDerivAt (fun z : ℝ => 2*d^3*z-3*d^4*z^2) (2*d^3-6*d^4*x) x ∧
    HasDerivAt (fun z : ℝ => 2*d^3-6*d^4*z) (-6*d^4) x := by
  unfold response
  refine ⟨?_,?_,?_,?_⟩
  · convert (((hasDerivAt_id x).const_mul (1-1/d)).add
      (((hasDerivAt_pow 3 x).const_mul (d^3)).div_const 3)).sub
      (((hasDerivAt_pow 4 x).const_mul (d^4)).div_const 4) using 1; ring
  · convert ((hasDerivAt_const x (1-1/d)).add ((hasDerivAt_pow 2 x).const_mul (d^3))).sub
      ((hasDerivAt_pow 3 x).const_mul (d^4)) using 1; ring
  · convert ((hasDerivAt_id x).const_mul (2*d^3)).sub
      ((hasDerivAt_pow 2 x).const_mul (3*d^4)) using 1; ring
  · convert (hasDerivAt_const x (2*d^3)).sub ((hasDerivAt_id x).const_mul (6*d^4)) using 1; ring

/-- All four one-sided derivatives on the actual compact interval. -/
theorem jet (d : ℝ) (hd : 2 ≤ d) :
    EqOn (iteratedDerivWithin 1 (response d) (interval d))
      (fun x => (1-1/d)+d^3*x^2-d^4*x^3) (interval d) ∧
    EqOn (iteratedDerivWithin 2 (response d) (interval d))
      (fun x => 2*d^3*x-3*d^4*x^2) (interval d) ∧
    EqOn (iteratedDerivWithin 3 (response d) (interval d))
      (fun x => 2*d^3-6*d^4*x) (interval d) ∧
    EqOn (iteratedDerivWithin 4 (response d) (interval d))
      (fun _ => -6*d^4) (interval d) := by
  have hd' : 0 < d := by linarith
  have un : UniqueDiffOn ℝ (interval d) := uniqueDiffOn_Icc (by positivity)
  have step (n : ℕ) (g g' : ℝ → ℝ)
      (hn : EqOn (iteratedDerivWithin n (response d) (interval d)) g (interval d))
      (hg : ∀ x, HasDerivAt g (g' x) x) :
      EqOn (iteratedDerivWithin (n+1) (response d) (interval d)) g' (interval d) := by
    intro x hx
    rw [iteratedDerivWithin_succ,derivWithin_congr hn (hn hx)]
    exact (hg x).hasDerivWithinAt.derivWithin (un x hx)
  have j1 := step 0 _ _ (by simp [EqOn]) (fun x => (derivatives d x).1)
  have j2 := step 1 _ _ j1 (fun x => (derivatives d x).2.1)
  have j3 := step 2 _ _ j2 (fun x => (derivatives d x).2.2.1)
  exact ⟨j1,j2,j3,step 3 _ _ j3 (fun x => (derivatives d x).2.2.2)⟩

theorem admissible (d : ℝ) (hd : 2 ≤ d) :
    let I := interval d
    ContDiffOn ℝ 4 (response d) I ∧ MonotoneOn (response d) I ∧ response d 0 = 0 ∧
    d*(1-iteratedDerivWithin 1 (response d) I 0) = 1 ∧
    iteratedDerivWithin 2 (response d) I 0 / d = 0 ∧
    iteratedDerivWithin 3 (response d) I 0 / d^3 = 2 ∧
    (∀ z ∈ I, |iteratedDerivWithin 4 (response d) I z| ≤ 6*d^4) ∧
    (∀ z ∈ I, 0 ≤ response d z ∧ response d z < 1) := by
  dsimp only
  have hd' : 0 < d := by linarith
  have hi : (0:ℝ) ∈ interval d := ⟨le_rfl,by positivity⟩
  have j := jet d hd
  have sm : ContDiff ℝ 4 (response d) := by
    apply ContDiff.sub
    · apply ContDiff.add
      · exact contDiff_const.mul contDiff_id
      · exact (contDiff_const.mul (contDiff_id.pow 3)).div_const _
    · exact (contDiff_const.mul (contDiff_id.pow 4)).div_const _
  have mono : MonotoneOn (response d) (interval d) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) sm.continuous.continuousOn
      (sm.differentiable (by norm_num)).differentiableOn
    intro z hz
    rw [interior_Icc] at hz
    rw [(derivatives d z).1.deriv]
    have hdz : d*z ≤ 1 := by
      have bound := (lt_div_iff₀ (sq_pos_of_pos hd')).mp hz.2
      apply (mul_le_mul_right hd').mp
      nlinarith only [bound,hd]
    have hfrac := (div_le_one hd').mpr (show 1 ≤ d by linarith)
    nlinarith only [hfrac,mul_nonneg (by positivity : 0 ≤ d^3*z^2) (sub_nonneg.mpr hdz)]
  have h0 : response d 0 = 0 := by simp [response]
  refine ⟨sm.contDiffOn,mono,h0,?_,?_,?_,?_,?_⟩
  · rw [j.1 hi]; field_simp
  · rw [j.2.1 hi]; simp
  · rw [j.2.2.1 hi]; field_simp
  · intro z hz; rw [j.2.2.2 hz]; simp [abs_mul,abs_of_nonneg (pow_nonneg hd'.le _)]
  · intro z hz
    refine ⟨h0 ▸ mono hi hz hz.1,?_⟩
    have htop : 2/d^2 ∈ interval d := ⟨hi.2,le_rfl⟩
    apply lt_of_le_of_lt (mono hz htop hz.2)
    unfold response
    rw [show (1-1/d)*(2/d^2)+d^3*(2/d^2)^3/3-d^4*(2/d^2)^4/4 =
      (6*d^2+2*d-12)/(3*d^4) by field_simp; ring]
    apply (div_lt_one (by positivity)).mpr
    have h2 : 4 ≤ d^2 := by nlinarith [sq_nonneg (d-2)]
    nlinarith only [hd,h2,mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg d),sq_nonneg (d-1)]

/-- At the admissible initial parameter d=2 even the one-sided barrier derivative
    is strictly positive everywhere. Its maximum is the right endpoint. -/
theorem finite_exception :
    (∀ z ∈ interval 2, 0 < derivWithin (barrier (response 2)) (interval 2) z) ∧
    StrictMonoOn (barrier (response 2)) (interval 2) := by
  have hd : (2:ℝ) ≤ 2 := le_rfl
  have hs := admissible 2 hd
  have un : UniqueDiffOn ℝ (interval 2) := uniqueDiffOn_Icc (by norm_num)
  have dpos (z : ℝ) (hz : z ∈ interval 2) : 0 < deriv (barrier (response 2)) z := by
    have hf := (derivatives 2 z).1
    rw [(barrier_derivative _ _ hf.differentiableAt (hs.2.2.2.2.2.2.2 z hz).2.ne).deriv]
    apply div_pos _ (sq_pos_of_pos (sub_pos.mpr (hs.2.2.2.2.2.2.2 z hz).2))
    unfold slopeNumerator
    rw [hf.deriv]
    have hz0 := hz.1
    have hz1 : z ≤ 1/2 := by convert hz.2 using 1; norm_num
    have poly := mul_nonneg (sq_nonneg (z-1/3)) (show 0 ≤ 2*z+1/3 by linarith)
    have diff : (1-1/(2:ℝ))+2^3*z^2-2^4*z^3 < 1 := by nlinarith only [poly]
    have fz : response 2 z ≤ z := by
      unfold response
      have h := mul_nonneg (sq_nonneg (z-1/3)) (show 0 ≤ 4*z+1 by linarith)
      nlinarith only [mul_nonneg hz0 h,hz0,mul_nonneg hz0 (sq_nonneg z)]
    nlinarith only [fz,mul_pos (show 0 < 1-z by linarith) (sub_pos.mpr diff)]
  have dh (z : ℝ) (hz : z ∈ interval 2) := barrier_derivative _ _ (derivatives 2 z).1.differentiableAt
    (hs.2.2.2.2.2.2.2 z hz).2.ne
  constructor
  · intro z hz
    rw [(dh z hz).differentiableAt.derivWithin (un z hz)]; exact dpos z hz
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun z hz => (dh z hz).continuousAt.continuousWithinAt)
    exact fun z hz => dpos z (interior_subset hz)

/-- An entire admissible family with d tending to infinity, with the
    initial response satisfying the strong finite exception above. -/
theorem counterexample_family :
    Filter.Tendsto (fun n : ℕ => (n : ℝ)+2) Filter.atTop Filter.atTop ∧
    CubicFold.Q 1 0 2 2 < -1 ∧
    (∀ n : ℕ, CubicFold.Data 2 ((n : ℝ)+2) 1 0 2 6 (response (n+2))) ∧
    (∀ z ∈ interval 2, derivWithin (barrier (response 2)) (interval 2) z ≠ 0) ∧
    (∀ z ∈ interval 2, z ≠ 1/2 → barrier (response 2) z < barrier (response 2) (1/2)) := by
  refine ⟨tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop,by norm_num [CubicFold.Q],?_,
    fun z hz => (finite_exception.1 z hz).ne',?_⟩
  · intro n
    let d : ℝ := n+2
    have hd : 2 ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨sm,mo,f0,first,second,third,fourth,_⟩ := admissible d hd
    exact ⟨by norm_num,by linarith,sm,mo,f0,first,second,third,fourth⟩
  · intro z hz hn
    apply finite_exception.2 hz (show (1/2:ℝ) ∈ interval 2 by norm_num [interval])
    exact lt_of_le_of_ne (by convert hz.2 using 1; norm_num) hn

end GTAll.CubicEndpoint
