import GTAll.PrescribedBrownianExtremeBudgets
namespace GTAll.Prescribed
open Filter Topology Real Set

/-- If two physical target probabilities agree on every bounded height
range, one high-success test below such a range controls all larger budgets
by monotonicity for both targets. -/
theorem all_budgets_from_one_high_test (U : ℕ → ℝ) (F G : ∀ n : ℕ,Fin (n+1) → ℝ)
    (mf : ∀ n,Monotone (F n)) (mg : ∀ n,Monotone (G n))
    (oneF : ∀ n a,F n a≤1) (oneG : ∀ n a,G n a≤1)
    (close : ∀ X,∀ ε>0,∀ᶠ n : ℕ in atTop,∀ a : Fin (n+1),(a.val:ℝ)≤X*U n → |G n a-F n a|<ε)
    (large : ∀ ε>0,∃ X : ℝ,∀ᶠ n : ℕ in atTop,∃ k : Fin (n+1),(k.val:ℝ)≤X*U n ∧ 1-ε<F n k) :
    ∀ ε>0,∀ᶠ n : ℕ in atTop,∀ a : Fin (n+1),|G n a-F n a|<ε := by
  intro ε ep
  have part := half_pos ep
  obtain ⟨X,good⟩ := large (ε/2) part
  filter_upwards [good,close X (ε/2) part] with n test compare
  obtain ⟨k,height,high⟩ := test
  intro a
  by_cases small : (a.val:ℝ)≤X*U n
  · exact (compare a small).trans (half_lt_self ep)
  · have ord : k≤a := by
      have r := height.trans_lt (lt_of_not_ge small)
      exact (show k.val<a.val by exact_mod_cast r).le
    have far := (abs_lt.mp (compare k height)).1
    have nest := mf n ord
    have stay := mg n ord
    exact abs_lt.mpr ⟨by linarith only [far,high,stay,oneF n a],by linarith only [nest,high,oneG n a,ep]⟩
end GTAll.Prescribed
