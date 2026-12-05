import GTAll.ERScale
import GTAll.PoissonResponse
import Mathlib.Analysis.Calculus.Taylor

namespace GTAll.ERCenter

open Set GTAll.Rows Finset

/-- Taylor's bound at a nonnegative Poisson intensity, also for signed bounded payoffs. -/
theorem response_taylor {g : ℕ → ℝ} {C : ℝ} (hg : ∀ k,|g k|≤C)
    (n : ℕ) {x : ℝ} (hx : 0≤x) :
    |response g x-∑ j ∈ range (n+1),((j.factorial:ℝ)⁻¹*x^j)*(delta^[j] g) 0| ≤
      (2^(n+1)*C)*x^(n+1)/n.factorial := by
  have sm (j : ℕ) : ContDiff ℝ j (response g) := by simpa using response_smooth hg 1 j
  let R := x+1
  have hr : 0<R := by dsimp [R]; linarith
  have hz : x∈Icc 0 R := ⟨hx,by dsimp [R]; linarith⟩
  have within (j : ℕ) (t : ℝ) (ht : t∈Icc 0 R) :
      iteratedDerivWithin j (response g) (Icc 0 R) t=iteratedDeriv j (response g) t := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hr) (sm j).contDiffAt ht]
  have bo (t : ℝ) (ht : t∈Icc 0 R) : ‖iteratedDerivWithin (n+1) (response g) (Icc 0 R) t‖≤2^(n+1)*C := by
    rw [within _ _ ht,Real.norm_eq_abs]
    simpa using response_derivative_bound (d:=1) hg zero_le_one ht.1 (n+1)
  have zero (j : ℕ) : iteratedDerivWithin j (response g) (Icc 0 R) 0 = (delta^[j] g) 0 := by
    rw [within _ _ ⟨le_rfl,hr.le⟩]; simpa using response_jet_zero hg 1 j
  simpa only [Real.norm_eq_abs,taylor_within_apply,zero, sub_zero,smul_eq_mul] using
    taylor_mean_remainder_bound hr.le (sm (n+1)).contDiffOn hz bo

/-- Simultaneous order-four and order-three expansions for the response and its
    intensity derivative. The remainders are explicitly bounded after normalization. -/
theorem poisson_fourth {c q d intensity : ℝ} {g : ℕ → ℝ} (law : ThresholdLaw c q d g) (hl : 0 ≤ intensity) :
    ∃ e f : ℝ, |e|≤32 ∧ |f|≤32 ∧
      response g intensity=g 1*intensity+s g*intensity^2/2+third g*intensity^3/6+fourth g*intensity^4/24+e*intensity^5 ∧
      response (delta g) intensity=g 1+s g*intensity+third g*intensity^2/2+fourth g*intensity^3/6+f*intensity^4 := by
  have h (k : ℕ) : |g k|≤1 := by rw [abs_of_nonneg (law.support k).1]; exact (law.support k).2
  have h' (k : ℕ) : |delta g k|≤2 := by simpa using GTAll.Prescribed.abs_delta h 1 k
  have first : delta g 0=g 1 := by simp [delta,law.zero]
  let F := g 1*intensity+s g*intensity^2/2+third g*intensity^3/6+fourth g*intensity^4/24
  let D := g 1+s g*intensity+third g*intensity^2/2+fourth g*intensity^3/6
  have b := response_taylor h 4 hl
  have v := response_taylor h' 3 hl
  norm_num [Finset.sum_range_succ,Nat.factorial,first,law.zero,Function.iterate_succ_apply'] at b v
  have b' : |response g intensity-F|≤32*intensity^5 := by
    convert b.trans (show (32:ℝ)*intensity^5/24≤32*intensity^5 by nlinarith [pow_nonneg hl 5]) using 1
    dsimp [F,s,third,fourth]; ring_nf
  have v' : |response (delta g) intensity-D|≤32*intensity^4 := by
    convert v.trans (show (32:ℝ)*intensity^4/6≤32*intensity^4 by nlinarith [pow_nonneg hl 4]) using 1
    dsimp [D,s,third,fourth]; ring_nf
  by_cases z : intensity=0
  · subst intensity; exact ⟨0,0,by norm_num,by norm_num,by simp [response_zero,law.zero],by simp [response_zero,first]⟩
  · let e := (response g intensity-F)/intensity^5
    let f := (response (delta g) intensity-D)/intensity^4
    have bound {t : ℝ} {k : ℕ} (a : |t|≤32*intensity^k) : |t/intensity^k|≤32 := by
      rw [abs_div,abs_of_pos (pow_pos (lt_of_le_of_ne hl (Ne.symm z)) k)]
      exact (div_le_iff₀ (pow_pos (lt_of_le_of_ne hl (Ne.symm z)) k)).mpr a
    exact ⟨e,f,bound b',bound v',by dsimp [e,F]; field_simp; ring,by dsimp [f,D]; field_simp; ring⟩

end GTAll.ERCenter
