import GTAll.MarkLaw
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace GTAll.HitTimes
open scoped Classical
open Finset

/- The time category can stand for an observed integer hit time or the
    additional category 'not yet hit by the common horizon'. -/
variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable def mass (p : X → ℝ) (s : Finset X) := ∑ x∈s,p x
noncomputable def score (s : Finset X) (q : ℝ) (x : X) := (if x∈s then 1 else 0)-q

theorem score_center (p : X → ℝ) (s : Finset X) (one : ∑ x,p x=1) :
    (∑ x,p x*score s (mass p s) x)=0 := by
  simp only [score,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,one,one_mul]
  simp [mass,mul_ite]

theorem score_variance (p : X → ℝ) (s : Finset X) (one : ∑ x,p x=1) :
    (∑ x,p x*(score s (mass p s) x)^2)=mass p s*(1-mass p s) := by
  let q := mass p s
  have sq (x) : p x*(score s q x)^2=(1-2*q)*(if x∈s then p x else 0)+q^2*p x := by
    by_cases h : x∈s <;> simp [score,h] <;> ring
  change (∑ x,p x*(score s q x)^2)=q*(1-q)
  simp_rw [sq]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,one]
  simp [q,mass]; ring

omit [Fintype X] in
theorem score_integral (p : X → ℝ) (s a : Finset X) (q : ℝ) :
    (∑ x∈a,p x*score s q x)=mass p (a ∩ s)-q*mass p a := by
  simp [score, mass,mul_sub,Finset.sum_sub_distrib,mul_ite,Finset.sum_ite_mem,Finset.sum_mul,Finset.mul_sum,mul_comm]

/-- Conditional mean of the final score on each individual history cell.
    The unrevealed cell is all remaining time categories. Any cell already hit
    may be refined using its entire observed history. The identity is scaled,
    so it also holds at zero-probability cells and at singular endpoint masses. -/
theorem forward_hazard (p : X → ℝ) {s u a : Finset X} (sub : s⊆u)
    (one : ∑ x,p x=1) (cell : a⊆s ∨ a=sᶜ) :
    (1-mass p s)*(∑ x∈a,p x*score u (mass p u) x)=
      (1-mass p u)*(∑ x∈a,p x*score s (mass p s) x) := by
  rw [score_integral,score_integral]
  rcases cell with hit|rfl
  · rw [Finset.inter_eq_left.mpr (hit.trans sub),Finset.inter_eq_left.mpr hit]; ring
  · have ps : mass p sᶜ=1-mass p s := by
      have eq := Finset.sum_add_sum_compl s p
      unfold mass; rw [one] at eq; linarith
    have diff : mass p (sᶜ ∩ u)=mass p u-mass p s := by
      have eq : sᶜ ∩ u=u \ s := by ext; simp [and_comm]
      rw [eq]; unfold mass
      linarith [Finset.sum_sdiff sub (f:=p)]
    have empty : sᶜ ∩ s=∅ := by ext x; simp
    rw [diff,ps,empty]; simp [mass]; ring

/-- Reverse-time hazard obtained by flipping the hit indicator. -/
theorem reverse_hazard (p : X → ℝ) {s u a : Finset X} (sub : s⊆u)
    (cell : a⊆uᶜ ∨ a=u) :
    mass p u*(∑ x∈a,p x*score s (mass p s) x)=
      mass p s*(∑ x∈a,p x*score u (mass p u) x) := by
  rw [score_integral,score_integral]
  rcases cell with no|rfl
  · have ds : a ∩ s=∅ := by
      ext i
      simp only [mem_inter,Finset.not_mem_empty,iff_false,not_and]
      intro hi hs; exact (Finset.mem_compl.mp (no hi)) (sub hs)
    have du : a ∩ u=∅ := by
      ext i
      simp only [mem_inter,Finset.not_mem_empty,iff_false,not_and]
      intro hi hu; exact (Finset.mem_compl.mp (no hi)) hu
    rw [ds,du]; simp [mass]; ring
  · rw [Finset.inter_eq_right.mpr sub,Finset.inter_self]; ring

end GTAll.HitTimes
