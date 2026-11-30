import GTAll.PrescribedGeneralMonotoneCut
import GTAll.PrescribedBrownianExtremeBudgets
namespace GTAll.Prescribed
open Set Filter Topology Real

/-- Two monotone physical rows of probabilities agree uniformly on every
legal integer budget if both converge at every positive scaled test budget
and at budget zero to the same continuous limiting height profile. -/
theorem uniform_agreement_on_rounded_height_tests (U : ℕ → ℝ) (up : ∀ᶠ n in atTop,0<U n)
    (f g : ∀ n,Fin (n+1) → ℝ) (fm : ∀ n,Monotone (f n)) (gm : ∀ n,Monotone (g n))
    (fp : ∀ n a,f n a∈Icc 0 1) (gp : ∀ n a,g n a∈Icc 0 1)
    (G : ℝ → ℝ) (ct : Continuous G) (mon : Monotone G) (rangeG : ∀ x,G x∈Icc 0 1)
    (bottom : Tendsto G atBot (𝓝 0)) (top : Tendsto G atTop (𝓝 1)) (below : ∀ x≤0,G x=0)
    (zero : Tendsto (fun n => f n 0) atTop (𝓝 0) ∧ Tendsto (fun n => g n 0) atTop (𝓝 0))
    (cuts : ∀ x>0,Tendsto (fun n => f n (brownianTestBudget n (U n) x)) atTop (𝓝 (G x)) ∧
      Tendsto (fun n => g n (brownianTestBudget n (U n) x)) atTop (𝓝 (G x))) :
    ∀ ε>0,∀ᶠ n in atTop,∀ a : Fin (n+1),|f n a-g n a|<ε := by
  let k (n : ℕ) (x : ℝ) := brownianTestBudget n (max (U n) 0) x
  have km (n : ℕ) : Monotone (k n) := fun x y h => min_le_min_right _ (Nat.floor_mono
    (mul_le_mul_of_nonneg_right h (le_max_right _ _)))
  have agree (x : ℝ) : Tendsto (fun n => f n (k n x)) atTop (𝓝 (G x)) ∧
      Tendsto (fun n => g n (k n x)) atTop (𝓝 (G x)) := by
    by_cases xp : 0<x
    · have eq : ∀ᶠ n in atTop,k n x=brownianTestBudget n (U n) x := up.mono fun n p => by simp only [k,max_eq_left p.le]
      exact ⟨(cuts x xp).1.congr' (eq.mono fun n h => congrArg (f n) h.symm),
        (cuts x xp).2.congr' (eq.mono fun n h => congrArg (g n) h.symm)⟩
    · have xn := le_of_not_gt xp
      have eq (n : ℕ) : k n x=0 := by
        apply Fin.ext
        simp only [k,brownianTestBudget,Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg xn (le_max_right _ _)),Nat.zero_min,Fin.val_zero]
      simpa only [eq,below x xn] using zero
  intro ε ep
  have first := uniform_monotone_cut G ct mon rangeG bottom top (fun n x => f n (k n x)) (fun n => (fm n).comp (km n))
    (fun n x => fp _ _) (fun x => (agree x).1) (ε/2) (half_pos ep)
  have second := uniform_monotone_cut G ct mon rangeG bottom top (fun n x => g n (k n x)) (fun n => (gm n).comp (km n))
    (fun n x => gp _ _) (fun x => (agree x).2) (ε/2) (half_pos ep)
  filter_upwards [first,second,up] with n one two pos
  intro a
  let x := (a.val:ℝ)/U n
  have exactCut : k n x=a := by
    apply Fin.ext
    simp [k,brownianTestBudget,x,max_eq_left pos.le,div_mul_cancel₀ _ pos.ne',min_eq_left (Nat.le_of_lt_succ a.isLt)]
  have low := one x
  have high := two x
  rw [exactCut] at low high
  rw [abs_sub_comm] at high
  exact (abs_sub_le _ (G x) _).trans_lt ((add_lt_add low high).trans_eq (add_halves ε))
end GTAll.Prescribed
