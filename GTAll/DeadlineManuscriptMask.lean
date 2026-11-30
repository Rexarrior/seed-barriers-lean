import GTAll.DeadlineSeedBudget

namespace GTAll.Service
open Finset GTAll.Quenched
open Classical

/-- The coefficient and individual-seed inequalities of eq:qc-mask at a
fixed realized graph and seed set. H₀ and k_H are the manuscript's reference
rank and center. M₁, M₂, S₂ and S₃ are evaluated on this actual partition. -/
noncomputable def manuscriptDeadlineMask {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]
    (M : Model V C) (order : List (C × V)) (c d q₂ B₀ C_A a₀ C₀ C_m kH : ℝ) : Prop :=
  let n : ℝ := Fintype.card V
  let ℓ := Real.log n
  let p := d/n
  let q₁ := (1-c/d)/d
  let A := (M.seed.card:ℝ)
  let L := (M.slow.card:ℝ)
  let M₁ := ((univ.filter (fun v => M.threshold v=1)).card:ℝ)
  let M₂ := ((univ.filter (fun v => M.threshold v=2)).card:ℝ)
  let z (i : C) := ((members M i).card:ℝ)
  let S₂ := ∑ i : C,(z i)^2
  let S₃ := ∑ i : C,(z i)^3
  let H₀ := B₀*n/d^4
  let A₀ := H₀/ℓ^5
  let ρ (k : ℝ) (h : ℕ) := retainedMass (1+p*S₂) (S₂/n*k) (p^2*S₃) h
  let f (h : ℕ) := expectedMass M (initial order ∅).seen p h
  |d*(1-M₁*p)-c|≤c/8 ∧ S₂∈Set.Icc (n/(2*c)) (2*n/c) ∧
  S₃∈Set.Icc (n*d^2/(2*c^3)) (2*n*d^2/c^3) ∧ M₂∈Set.Icc (n*q₂/2) (3*n*q₂/2) ∧
  (∀ i,z i≤C_A*d^2*ℓ) ∧ |M₁-n*q₁|≤a₀*n/(C₀*d^2*ℓ^2) ∧ |S₂/n-1/c|≤a₀/ℓ^2 ∧
  |M₂/(n*q₂)-1|≤a₀/ℓ^2 ∧ |A-kH|≤A₀/C_m ∧ |((M.slow∩M.seed).card:ℝ)-A*L/n|≤A₀/C_m ∧
  ∀ h : ℕ,(h:ℝ)≤H₀ → |(h:ℝ)+f h-ρ A h|≤d*A₀/C_m

/-- From the literal mask, a single tolerance controls the change of both
seed terms in the retained profile at every integer rank below H₀. -/
theorem actual_mask_seed_bounds {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]
    (M : Model V C) (order : List (C × V)) {c d q₂ B₀ C_A a₀ C₀ C_m kH : ℝ}
    (np : 0<(Fintype.card V:ℝ)) (mask : manuscriptDeadlineMask M order c d q₂ B₀ C_A a₀ C₀ C_m kH) :
    let n : ℝ := Fintype.card V
    let A₀ := (B₀*n/d^4)/(Real.log n)^5
    let p := d/n
    let S₂ := ∑ i : C,((members M i).card:ℝ)^2
    let S₃ := ∑ i : C,((members M i).card:ℝ)^3
    let ρ (h : ℕ) := retainedMass (1+p*S₂) (S₂/n*kH) (p^2*S₃) h
    ∀ h : ℕ,(h:ℝ)≤B₀*n/d^4 →
      |((M.slow∩M.seed).card:ℝ)-kH*M.slow.card/n|≤A₀/C_m+A₀/C_m ∧
      |(h:ℝ)+expectedMass M (initial order ∅).seen p h-ρ h|≤d*A₀/C_m+(S₂/n)*(A₀/C_m) := by
  obtain ⟨_,_,_,_,_,_,_,_,seeds,outside,profile⟩ := mask
  dsimp only
  intro h hu
  exact deadline_mask_budget_shift np (Nat.cast_nonneg M.slow.card) (by exact_mod_cast card_le_univ M.slow)
    (sum_nonneg (fun _ _ => sq_nonneg _)) seeds outside (profile h hu)

end GTAll.Service
