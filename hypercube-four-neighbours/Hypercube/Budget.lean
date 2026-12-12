import Mathlib.Tactic
namespace Hypercube.Budget

def target (d : ℕ) := (d * (d^2 + 3*d + 14) + 23) / 24 + 1
def two (n : ℕ) := 1 + n / 2
def three (n : ℕ) := 1 + n*(n+3)/6
def marked (n : ℕ) := 1 + (16 + 9*n + 3*(n*(n-1)/2) + 3)/4

private theorem residue (q : ℕ) : ∃ a, q = 2*a ∨ q = 2*a+1 := ⟨q/2, by omega⟩

/-- Cost of the three ordinary labelled cubes. -/
theorem labelled_cost (q : ℕ) (k : ℕ) (hk : k = 4 ∨ k = 8 ∨ k = 12) :
    target (6*q) + (3*k/4)*three (6*q) + (k*(k-1)/4)*two (6*q) +
      (k*(k-1)*(k-2)/24) = target (6*q+k) := by
  obtain ⟨a,rfl|rfl⟩ := residue q <;> rcases hk with rfl|rfl|rfl <;>
    simp only [target, two, three] <;> norm_num <;> ring_nf <;> omega

theorem marked_step (q : ℕ) : marked (2*q+8) = marked (2*q) + 6*(2*q)+39 := by
  cases q with
  | zero => decide
  | succ q =>
    simp only [marked, Nat.mul_succ]
    have h₁ : 2*q+2+8-1 = 2*q+9 := by omega
    have h₂ : 2*q+2-1 = 2*q+1 := by omega
    rw [h₁,h₂]
    ring_nf
    omega

/-- Removing the single root and adding the marked exterior gives the exact
rounded value also at odd dimensions. -/
theorem glue_cost (q : ℕ) : target (2*q) - 1 + marked (2*q) = target (2*q+3) := by
  obtain ⟨a,ha⟩ : ∃ a, q = 6*a ∨ q = 6*a+1 ∨ q = 6*a+2 ∨ q = 6*a+3 ∨ q = 6*a+4 ∨ q = 6*a+5 :=
    ⟨q/6, by omega⟩
  have pair (x : ℕ) : (2*x)*(2*x-1) = 2*(2*x*x-x) := by
    cases x with
    | zero => rfl
    | succ x =>
      have h : 2*(x+1)-1 = 2*x+1 := by omega
      rw [h]
      have h' : 2*(x+1)*(x+1) - (x+1) = 2*x*x+3*x+1 := by
        apply Nat.sub_eq_of_eq_add
        ring
      rw [h']; ring
  have off (x : ℕ) : 2*x*x-x+x = 2*x*x := Nat.sub_add_cancel (by nlinarith [Nat.le_mul_self x])
  have eqtri : (2*q)*(2*q-1)/2+q = 2*q*q := by rw [pair]; simpa using off q
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [target,marked,Nat.add_sub_cancel] <;> ring_nf at eqtri ⊢ <;> omega

theorem choose_frame (d : ℕ) (hd : 17 ≤ d) (ho : d % 2 = 1) :
    ∃ k t, (k = 4 ∨ k = 8 ∨ k = 12) ∧ 0 < t ∧ t % 6 = 0 ∧ d = t+k+3 := by
  by_cases h : d % 6 = 1
  · exact ⟨4,d-7,Or.inl rfl,by omega,by omega,by omega⟩
  by_cases h' : d % 6 = 5
  · exact ⟨8,d-11,Or.inr (Or.inl rfl),by omega,by omega,by omega⟩
  exact ⟨12,d-15,Or.inr (Or.inr rfl),by omega,by omega,by omega⟩

end Hypercube.Budget
