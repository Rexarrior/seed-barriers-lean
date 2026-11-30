import GTAll.Center

namespace GTAll.Rows
/-- Expectation of a payoff of the hit count after n independent Bernoulli(p)
    trials, conditioning on the first trial. Adapted from N1 v3 Empirical. -/
noncomputable def bin (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | m+1, f => (1-p)*bin p m f + p*bin p m (fun j => f (j+1))

private theorem binQuadratic (p A B C : ℝ) (m : ℕ) :
    bin p m (fun j => A*(j:ℝ)^2+B*j+C) =
      A*((m*p)^2 + m*p*(1-p)) + B*(m*p) + C := by
  induction m generalizing B C with
  | zero => simp [bin]
  | succ m ih =>
    have eqf : (fun j : ℕ => A*((j+1:ℕ):ℝ)^2 + B*(j+1:ℕ) + C) =
        (fun j : ℕ => A*(j:ℝ)^2 + (2*A+B)*j + (A+B+C)) := by
      funext j
      push_cast
      ring
    simp only [bin, eqf, ih]
    push_cast
    ring


theorem affine (p A B : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    bin p m (fun j => A*f j+B) = A*bin p m f+B := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [bin, ih, ih (fun j => f (j+1))]
    ring

/-- Condition on the latent mark count in each row, then on whether its
    independent threshold has been reached. g j is the threshold CDF.
    The continuation f accepts the total number of crossed nonseed rows. -/
noncomputable def hitRows (p : ℝ) (t : ℕ) (g : ℕ → ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | m+1, f => bin p t (fun j => (1-g j)*hitRows p t g m f +
      g j * hitRows p t g m (fun k => f (k+1)))

theorem binomial_hit_rows (p : ℝ) (t m : ℕ) (g f : ℕ → ℝ) :
    hitRows p t g m f = bin (bin p t g) m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [hitRows, ih, bin]
    let a := bin (bin p t g) m f
    let b := bin (bin p t g) m (fun j => f (j+1))
    change bin p t (fun j => (1-g j)*a + g j*b) = (1-bin p t g)*a+bin p t g*b
    have eqf : (fun j => (1-g j)*a + g j*b) = (fun j => (b-a)*g j+a) := by
      funext j
      ring
    rw [eqf, affine]
    ring

/-- Mean and variance of the *normalized random variable* for the actual
    row-construction, for all finite n,a,t and arbitrary independent
    threshold CDF g. Scaling is inside the expectation on the left. -/
theorem seed_variance (p : ℝ) (t n a : ℕ) (g : ℕ → ℝ) (h : bin p t g ≠ 1) :
    let Q := bin p t g
    let m := n-a
    let Z (j : ℕ) := ((j:ℝ)-m*Q)/(1-Q)
    hitRows p t g m Z = 0 ∧ hitRows p t g m (fun j => (Z j - hitRows p t g m Z)^2)
      = m*Q/(1-Q) := by
  dsimp only
  let q := bin p t g
  let m := n-a
  have hn : 1-q ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  let Z (j : ℕ) := ((j:ℝ)-m*q)/(1-q)
  change hitRows p t g m Z = 0 ∧ hitRows p t g m (fun j => (Z j-hitRows p t g m Z)^2)
    = m*q/(1-q)
  have h₁ (j : ℕ) : Z j = 0*(j:ℝ)^2+(1/(1-q))*j+(-(m:ℝ)*q/(1-q)) := by dsimp [Z]; field_simp; ring
  have h₂ (j : ℕ) : (Z j)^2 = (1/(1-q)^2)*(j:ℝ)^2+
      (-2*m*q/(1-q)^2)*j+(m*q)^2/(1-q)^2 := by dsimp [Z]; field_simp; ring
  have mean : hitRows p t g m Z = 0 := by
    rw [binomial_hit_rows, funext h₁, binQuadratic]
    change 0*((m*q)^2+m*q*(1-q))+(1/(1-q))*(m*q)+(-(m:ℝ)*q/(1-q))=0
    ring
  refine ⟨mean, ?_⟩
  simp only [mean, sub_zero]
  rw [binomial_hit_rows, funext h₂, binQuadratic]
  change 1/(1-q)^2*((m*q)^2+m*q*(1-q))+
    (-2*m*q/(1-q)^2)*(m*q)+(m*q)^2/(1-q)^2=m*q/(1-q)
  field_simp
  ring

/-- A pointwise CDF bound and an all-zero sequence of Bernoulli marks
    give a strictly positive denominator, uniformly in the threshold support. -/
theorem no_marks (p : ℝ) (hp : 0 ≤ p) (h₁ : p < 1) (m : ℕ) (g : ℕ → ℝ)
    (h0 : g 0 = 0) (hg : ∀ j, g j ≤ 1) : bin p m g < 1 := by
  have bound (k : ℕ) (f : ℕ → ℝ) (hf : ∀ j, f j ≤ 1) : bin p k f ≤ 1 := by
    induction k generalizing f with
    | zero => exact hf 0
    | succ k ih =>
      simp only [bin]
      nlinarith only [mul_le_mul_of_nonneg_left (ih f hf) (sub_pos.mpr h₁).le,
        mul_le_mul_of_nonneg_left (ih (fun j => f (j+1)) (fun j => hf (j+1))) hp]
  induction m with
  | zero => simp [bin,h0]
  | succ m ih =>
    simp only [bin]
    nlinarith only [mul_lt_mul_of_pos_left ih (sub_pos.mpr h₁),
      mul_le_mul_of_nonneg_left (bound m (fun j => g (j+1)) (fun j => hg (j+1))) hp]

end GTAll.Rows
