import GTAll.Rows

namespace GTAll.Rows

def delta (g : ℕ → ℝ) (j : ℕ) := g (j+1)-g j

theorem bin_sub (p : ℝ) (k : ℕ) (g h : ℕ → ℝ) :
    bin p k (fun j => g j - h j) = bin p k g-bin p k h := by
  induction k generalizing g h with
  | zero => rfl
  | succ k ih =>
    simp only [bin, ih, ih (fun j => g (j+1)) (fun j => h (j+1))]
    ring

theorem increment (p : ℝ) (t : ℕ) (g : ℕ → ℝ) :
    bin p (t+1) g - bin p t g = p*bin p t (delta g) := by
  change bin p (t+1) g - bin p t g = p*bin p t (fun j => g (j+1)-g j)
  rw [bin, bin_sub]
  ring

theorem curvature (p : ℝ) (t : ℕ) (g : ℕ → ℝ) :
    (bin p (t+2) g - bin p (t+1) g) - (bin p (t+1) g - bin p t g) =
    p^2 * bin p t (delta (delta g)) := by
  rw [increment, increment, ← mul_sub, increment]
  ring

/-- Binomial differentiation at every real argument; it restricts to ordinary
    Bernoulli probabilities on [0,1]. No limiting smoothness is assumed. -/
theorem bin_deriv (p : ℝ) (m : ℕ) (g : ℕ → ℝ) :
    HasDerivAt (fun z => bin z (m+1) g) (((m:ℝ)+1)*bin p m (delta g)) p := by
  induction m generalizing g with
  | zero =>
    have hh := (((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p)).mul_const (g 0)).add
      ((hasDerivAt_id p).mul_const (g 1))
    convert hh using 1
    simp [bin, delta, id, sub_eq_add_neg, add_comm]
  | succ m ih =>
    have hh := (((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p)).mul (ih g)).add
      ((hasDerivAt_id p).mul (ih (fun j => g (j+1))))
    convert hh using 1
    simp only [id, Nat.cast_add, Nat.cast_one, zero_sub, neg_one_mul, one_mul]
    change ((m:ℝ)+1+1)*bin p (m+1) (delta g) =
      -(bin p (m+1) g)+(1-p)*(((m:ℝ)+1)*bin p m (delta g))+
      (bin p (m+1) (fun j => g (j+1))+p*(((m:ℝ)+1)*bin p m (fun j => delta g (j+1))))
    have hd := bin_sub p (m+1) (fun j => g (j+1)) g
    change bin p (m+1) (delta g) = _ at hd
    rw [bin] at hd ⊢
    linarith only [hd]

theorem at_zero (m : ℕ) (g : ℕ → ℝ) : bin 0 m g = g 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [bin, ih]

/-- A CDF of any positive integer threshold, with q its mass function. -/
theorem first_four (g q : ℕ → ℝ) (mass : ∀ j, delta g j = q (j+1)) :
    delta g 0 = q 1 ∧ delta (delta g) 0 = q 2-q 1 ∧
    delta (delta (delta g)) 0 = q 3-2*q 2+q 1 ∧
    delta (delta (delta (delta g))) 0 = q 4-3*q 3+3*q 2-q 1 := by
  refine ⟨mass 0, ?_, ?_, ?_⟩
  · exact congrArg₂ (·-·) (mass 1) (mass 0)
  · change (delta g 2-delta g 1)-(delta g 1-delta g 0) = _
    rw [mass,mass,mass]
    ring
  · change ((delta g 3-delta g 2)-(delta g 2-delta g 1))-
      ((delta g 2-delta g 1)-(delta g 1-delta g 0)) = _
    rw [mass,mass,mass,mass]
    ring

/-- Every derivative of the prescribed binomial response, including the case
    of fewer trials than differentiations, where the falling factorial vanishes. -/
theorem bin_deriv_iter (m j : ℕ) (g : ℕ → ℝ) :
    (deriv : (ℝ → ℝ) → ℝ → ℝ)^[j] (fun z => bin z m g) =
      fun z => (m.descFactorial j : ℝ)*bin z (m-j) (delta^[j] g) := by
  induction j with
  | zero => simp [Nat.descFactorial_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,deriv_const_mul_field']
    funext z
    cases h : m-j with
    | zero =>
      simp [h,bin,Nat.descFactorial_succ,show m-(j+1)=0 by omega]
    | succ k =>
      rw [(bin_deriv z k (delta^[j] g)).deriv]
      simp only [Nat.descFactorial_succ,h,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
        Function.iterate_succ_apply',show m-(j+1)=k by omega]
      ring

theorem bin_deriv_zero (m j : ℕ) (g : ℕ → ℝ) :
    ((deriv : (ℝ → ℝ) → ℝ → ℝ)^[j] (fun z => bin z m g)) 0 =
      (m.descFactorial j : ℝ)*(delta^[j] g) 0 := by simp [bin_deriv_iter,at_zero]

end GTAll.Rows
