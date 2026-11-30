import GTAll.OutsideSeedCount
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Clocks Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
local instance prescribedClassMomentSpace : MeasurableSpace (Finset V) := ⊤
local instance prescribedClassMomentDiscrete : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

/-- Each class contributes at most its expected seed count to the total of class variances. -/
theorem seed_class_quadratic_price (k : ℕ) (hk : k≤Fintype.card V) (O : Finset V) :
    (∫ S : Finset V,(((S∩O).card:ℝ)-(k/(Fintype.card V:ℝ))*O.card)^2 ∂seeds k hk)≤
      (k/(Fintype.card V:ℝ))*O.card := by
  let μ := seeds (V:=V) k hk
  let inside (S : Finset V) : ℝ := (S∩O).card
  let A (v : ↥O) : Finset V := {v.val}
  have distinct (u v : ↥O) (ne : u≠v) : Disjoint (A u) (A v) := by
    have nv : u.val≠v.val := fun eq => ne (Subtype.ext eq)
    simpa [A] using Ne.symm nv
  have form (S : Finset V) : (∑ v : ↥O,seedContribution (A v) S)=inside S := by
    simp [A,seedContribution,seedHit,inside,Finset.sum_coe_sort,sum_ite_mem,inter_comm,Finset.filter_attach,Finset.filter_mem_eq_inter]
    apply card_bij (fun a _ => a.val)
    · intro a ha; exact mem_inter.mpr ⟨a.property,(mem_filter.mp ha).2⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro a ha
      exact ⟨⟨a,(mem_inter.mp ha).1⟩,mem_filter.mpr ⟨Finset.mem_attach _ _,(mem_inter.mp ha).2⟩,rfl⟩
  have bound := seeded_mass_variance k hk A distinct
  change variance (fun S => ∑ v : ↥O,seedContribution (A v) S) μ≤_ at bound
  simp_rw [form] at bound
  rw [variance_eq_integral (measurable_of_countable inside).aemeasurable] at bound
  have mean : (∫ S,inside S ∂μ)=(k/(Fintype.card V:ℝ))*O.card := seed_class_mean k hk O
  rw [mean] at bound
  simpa [A,inside,μ] using bound

end GTAll.Quenched
