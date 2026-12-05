import GTAll.Closure

import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GTAll.Energy
open Finset

/-- Count all r-element completing-parent sets which contain a specified
    vertex. Using k+1 avoids any convention about a negative lower index. -/
theorem parent_frequency {V : Type*} [DecidableEq V] (P : Finset V) (v : V)
    (hv : v ∈ P) (k : ℕ) :
    ((P.powersetCard (k+1)).filter (fun s => v ∈ s)).card = (P.card-1).choose k := by
  have he : ((P.powersetCard (k+1)).filter (fun s => v ∈ s)) =
      ((P.erase v).powersetCard k).image (insert v) := by
    ext s
    constructor
    · intro hs
      obtain ⟨hP, hvs⟩ := mem_filter.mp hs
      obtain ⟨sub, size⟩ := mem_powersetCard.mp hP
      refine mem_image.mpr ⟨s.erase v, mem_powersetCard.mpr ⟨erase_subset_erase v sub, ?_⟩,
        insert_erase hvs⟩
      rw [card_erase_of_mem hvs, size]
      omega
    · intro hs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
      obtain ⟨sub, size⟩ := mem_powersetCard.mp ha
      have hno : v ∉ a := fun h => (not_mem_erase v P) (sub h)
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hv (sub.trans (erase_subset _ _)),
        by rw [card_insert_of_not_mem hno,size]⟩, mem_insert_self _ _⟩
  rw [he, card_image_of_injOn, card_powersetCard, card_erase_of_mem hv]
  intro a ha b hb hh
  have hna : v ∉ a := fun h => (not_mem_erase v P) ((mem_powersetCard.mp ha).1 h)
  have hnb : v ∉ b := fun h => (not_mem_erase v P) ((mem_powersetCard.mp hb).1 h)
  simpa [erase_insert hna, erase_insert hnb] using congrArg (fun s : Finset V => s.erase v) hh

theorem coefficient_sum {V : Type*} [DecidableEq V] (P : Finset V) (k : ℕ) (a : V → ℝ) :
    ∑ s ∈ P.powersetCard (k+1), (((k+1:ℕ):ℝ) + ∑ v ∈ s, a v) =
      ((k+1:ℕ):ℝ)*(P.card.choose (k+1):ℕ) +
      ((P.card-1).choose k : ℕ)*(∑ v ∈ P, a v) := by
  rw [sum_add_distrib]
  congr 1
  · simp [card_powersetCard, mul_comm]; ring
  calc
    _ = ∑ s ∈ P.powersetCard (k+1), ∑ v ∈ P, if v ∈ s then a v else 0 := by
      apply sum_congr rfl
      intro s hs
      rw [sum_ite_mem, inter_eq_right.mpr (mem_powersetCard.mp hs).1]
    _ = ∑ v ∈ P, ∑ s ∈ P.powersetCard (k+1), if v ∈ s then a v else 0 := sum_comm
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro v hv
      rw [← sum_filter, sum_const, nsmul_eq_mul, parent_frequency P v hv k]

theorem gain_coefficient (b r : ℕ) (hr : 0 < r) (hb : 0 < b) :
    r*b.choose r = b*(b-1).choose (r-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  simpa [Nat.mul_comm] using (Nat.succ_mul_choose_eq j k).symm

/-- Solve the two inequalities. Their probabilistic derivation from histories
    is a separate obligation. -/
theorem contraction_conclusion (u K b Γ F L : ℝ) (hu : 0 ≤ u) (hg : 0 ≤ Γ)
    (hf : F ≤ u*(K+L)) (hl : L ≤ b*Γ+Γ*(F+L)) (he : 0 < 1-(1+u)*Γ) :
    let Λ := Γ*(b+u*K)/(1-(1+u)*Γ)
    L ≤ Λ ∧ F ≤ u*(K+Λ) := by
  have bound : L ≤ Γ*(b+u*K)/(1-(1+u)*Γ) := by
    apply (le_div_iff₀ he).mpr
    nlinarith only [hl,mul_le_mul_of_nonneg_left hf hg]
  exact ⟨bound,hf.trans (mul_le_mul_of_nonneg_left (add_le_add_left bound K) hu)⟩

end GTAll.Energy
