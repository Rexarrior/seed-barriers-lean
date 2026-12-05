import GTAll.DeadlineBroadCap
import GTAll.DeadlinePopulationBounds

namespace GTAll.Quenched

/-- A single upper-mass payment into the original smaller cap covers the
deterministic ceiling R₀ and every earlier numerical rank. -/
theorem capped_early_mass {s b t F err ℓ T R : ℝ} (u : ℕ) (tp : 0≤t) (bp : 0≤b)
    (uf : (u:ℝ)≤F) (sl : 0≤s-t*F) (ℓlarge : 2≤ℓ) (Tn : 0≤T) (span : T≤R)
    (cap : retainedMass s b t u+err≤(⌊(1-4/ℓ^2)*min (retainedMass s b t F) T⌋₊:ℝ)) :
    ∀ h≤u,0≤retainedMass s b t h ∧ retainedMass s b t h+err≤R := by
  have ρF := (retained_mass_between tp bp sl (le_refl F) ((Nat.cast_nonneg u).trans uf) (le_refl F)).1
  have frac : 4/ℓ^2≤1 := (div_le_one (by nlinarith : 0<ℓ^2)).mpr (by nlinarith)
  have raw := min_le_right (retainedMass s b t F) T
  have inT := (mul_le_of_le_one_left (le_min ρF Tn) (sub_le_self _ (by positivity : 0≤4/ℓ^2))).trans raw
  have max := (Nat.floor_le (mul_nonneg (sub_nonneg.mpr frac) (le_min ρF Tn))).trans inT
  intro h hu
  have bounds := retained_mass_between tp bp sl uf (Nat.cast_nonneg h) (by exact_mod_cast hu)
  exact ⟨bounds.1,(add_le_add_right bounds.2 err).trans (cap.trans (max.trans span))⟩

/-- Budget for all queue errors in units of A₀. The coefficient multiplying
the mass perturbation is bounded by C/d at the true row cutoff p=d/n. -/
theorem deadline_queue_budget_payment {n d R M N A b e₀ t ε K C seedC twoC a : ℝ}
    (np : 0<n) (dp : 0<d) (An : 0≤A) (mn : 0≤M) (mmax : M≤n) (rn : 0≤R)
    (k₀ : 0≤K) (cut : R≤C*n/d^3) (shift : t+e₀≤K*d*A)
    (seed : ε≤seedC*A) (mark : b≤twoC*A)
    (replace : N*(((d/n)*R)^3/3+(d/n)^2*R/2)+(M-N)*(d/n)^2*R^2/2≤A)
    (amount : (seedC+2*twoC+1+C*K)*A≤a) :
    ε+2*b+N*(((d/n)*R)^3/3+(d/n)^2*R/2)+(M-N)*(d/n)^2*R^2/2+M*(d/n)^2*R*(t+e₀)≤a := by
  have pn := sq_nonneg (d/n)
  have limit : M*(d/n)^2*R≤C/d :=
    (mul_le_mul (mul_le_mul_of_nonneg_right mmax pn) cut rn (mul_nonneg np.le pn)).trans_eq (by field_simp; ring)
  have Kp := mul_nonneg (mul_nonneg k₀ dp.le) An
  have err : M*(d/n)^2*R*(t+e₀)≤(C*K)*A := by
    apply (mul_le_mul_of_nonneg_left shift (mul_nonneg (mul_nonneg mn pn) rn)).trans
    exact (mul_le_mul_of_nonneg_right limit Kp).trans_eq (by field_simp; ring)
  linarith only [seed,mark,replace,err,amount]

end GTAll.Quenched
