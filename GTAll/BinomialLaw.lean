import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset

import GTAll.MarkLaw
import Mathlib.Data.Finset.Powerset

namespace GTAll.Marks
open Finset MeasureTheory
open scoped ENNReal

/-- Closed binomial PMF for the counting-measure definition in MarkLaw.
    This removes dependence on a particular enumeration of the trials. -/
theorem binomial_mass (I : Type*) [Fintype I] (b : Measure Bool) [IsProbabilityMeasure b] (k : ℕ) :
    binomLaw I b {k} = (Fintype.card I).choose k * (b {true})^k *
      (1-b {true})^(Fintype.card I-k) := by
  classical
  let bits (A : Finset I) (i : I) := decide (i ∈ A)
  have filt (A : Finset I) : univ.filter (fun i => bits A i = true) = A := by
    ext i; simp [bits]
  have inj : Function.Injective bits := by
    intro A B he
    rw [← filt A, he, filt]
  have ev : (fun f : I → Bool => (univ.filter (fun i => f i = true)).card) ⁻¹' {k} =
      ⋃ A ∈ (univ : Finset I).powersetCard k, ({bits A} : Set (I → Bool)) := by
    ext f
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iUnion]
    constructor
    · intro h
      refine ⟨univ.filter (fun i => f i = true),mem_powersetCard.mpr ⟨subset_univ _,h⟩,?_⟩
      funext i
      cases hi : f i <;> simp [bits,hi]
    · rintro ⟨A,ha,rfl⟩
      rw [filt]
      exact (mem_powersetCard.mp ha).2
  have single (A : Finset I) : Measure.pi (fun _ : I => b) {bits A} =
      (b {true})^A.card * (b {false})^(Fintype.card I-A.card) := by
    rw [← Set.univ_pi_singleton,Measure.pi_pi,← Finset.prod_filter_mul_prod_filter_not
      univ (fun i => i ∈ A)]
    have htrue : ∏ i ∈ univ.filter (fun i => i ∈ A), b {bits A i} = ∏ _i ∈ A, b {true} := by
      rw [show univ.filter (fun i => i ∈ A) = A by ext; simp]
      exact prod_congr rfl (fun i hi => by simp [bits,hi])
    have hfalse : ∏ i ∈ univ.filter (fun i => i ∉ A), b {bits A i} = ∏ _i ∈ Aᶜ, b {false} := by
      rw [show univ.filter (fun i => i ∉ A) = Aᶜ by ext; simp]
      exact prod_congr rfl (fun i hi => by simp [bits,mem_compl.mp hi])
    rw [htrue,hfalse]
    simp [Finset.card_compl]
  have hdis : Set.PairwiseDisjoint (↑((univ : Finset I).powersetCard k)) (fun A => ({bits A} : Set (I → Bool))) := by
    intro A _ B _ hne
    exact Set.disjoint_singleton.mpr (fun h => hne (inj h))
  rw [binomLaw,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),ev,
    measure_biUnion_finset hdis (fun _ _ => measurableSet_singleton _)]
  have bf : b {false} = 1-b {true} := by
    rw [← prob_compl_eq_one_sub (measurableSet_singleton true)]
    congr 1
    ext x
    cases x <;> simp
  calc
    _ = ∑ _A ∈ (univ : Finset I).powersetCard k, (b {true})^k*(1-b {true})^(Fintype.card I-k) := by
      apply sum_congr rfl
      intro A hA
      rw [single,(mem_powersetCard.mp hA).2,bf]
    _ = _ := by simp [card_powersetCard, mul_assoc]

end GTAll.Marks
