import GTAll.EnergyCaps

namespace GTAll.Energy

open Finset GTAll.Revealment

variable {C V : Type*} [Fintype C]

/-- Summation over the original component labels pays their frozen sizes,
    independently of how many components survive a particular deletion. -/
theorem sum_component_gains {p K A : ℝ} (z : C → ℕ) (F : C → ℝ)
    (bound : ∀ i,F i ≤ p*(z i:ℝ)^2*(K+A)) :
    ∑ i,F i ≤ (p*∑ i,(z i:ℝ)^2)*(K+A) := by
  apply (sum_le_sum (fun i _ => bound i)).trans_eq
  simp only [sum_mul,mul_sum]

/-- Sum once for every nonordinary target, keeping its own additionally
    deleted exterior. The parent contribution and the additive term have
    the same gain after applying r choose(b,r) = b choose(b-1,r-1). -/
theorem sum_parent_gains {p A : ℝ} {b : ℕ} (hb : 0<b) (targets : Finset V)
    (k : V → ℕ) (L : V → ℝ)
    (bound : ∀ u ∈ targets,L u ≤ (↑(k u+1) : ℝ)*b.choose (k u+1)*p^(k u+1) +
      ((b-1).choose (k u)*p^(k u+1))*A) :
    let gain := ∑ u ∈ targets,((b-1).choose (k u) : ℝ)*p^(k u+1)
    ∑ u ∈ targets,L u ≤ b*gain + gain*A := by
  dsimp only
  rw [mul_sum,sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro u hu
  have id : (↑(k u+1):ℝ)*b.choose (k u+1) = b*((b-1).choose (k u):ℝ) := by
    exact_mod_cast (by simpa only [Nat.add_sub_cancel] using gain_coefficient b (k u+1) (by omega) hb)
  apply (bound u hu).trans_eq
  rw [id]
  ring

/-- Grouping the target-indexed gain by threshold recovers the manuscript's
    original counts n_r even if all targets of a given threshold are deleted. -/
theorem gain_by_threshold (targets : Finset V) (r : V → ℕ) (b : ℕ) (p : ℝ) :
    ∑ u ∈ targets,((b-1).choose (r u-1):ℝ) * p^(r u) =
      ∑ j ∈ targets.image r, ((targets.filter (fun u => r u=j)).card : ℝ) *
        ((b-1).choose (j-1):ℝ) * p^j := by
  classical
  let w (j : ℕ) : ℝ := ((b-1).choose (j-1):ℝ)*p^j
  have eq (u : V) (hu : u ∈ targets) :
      (∑ j ∈ targets.image r,if r u=j then w j else 0) = w (r u) := by
    simp [mem_image_of_mem _ hu]
  calc
    _ = ∑ u ∈ targets,∑ j ∈ targets.image r,if r u=j then w j else 0 :=
      sum_congr rfl (fun u hu => (eq u hu).symm)
    _ = ∑ j ∈ targets.image r,∑ u ∈ targets,if r u=j then w j else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      dsimp only [w]
      ring

end GTAll.Energy
