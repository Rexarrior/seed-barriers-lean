import GTAll.AvoidanceBound
namespace GTAll.Enumeration
open Finset MeasureTheory
variable {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]

/-- Drop only the forbidden witnesses adjacent to a new, arbitrary external
matching cylinder. Its support may have more than four ends. The conditional
price under the full history increases by at most the local mass correction. -/
theorem external_event_lopsided_price (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : I → Set Ω) (near : I → Finset I) (p : I → ℝ) (pn : ∀ i,0≤p i)
    (small : ∀ i,∑ j∈near i,p j≤1/4)
    (old : ∀ i T,i∉T → Disjoint T (near i) → μ.real (E i∩avoids E T)≤p i*μ.real (avoids E T))
    (B : Set Ω) (N : Finset I) (c : ℝ) (cn : 0≤c)
    (localMass : ∑ i∈N,p i≤1/4)
    (free : ∀ U,Disjoint U N → μ.real (B∩avoids E U)≤c*μ.real (avoids E U)) (T : Finset I) :
    μ.real (B∩avoids E T)≤2*c*μ.real (avoids E T) := by
  classical
  let U := T \ N
  let J := T ∩ N
  have sub : U⊆T := sdiff_subset
  have disj : Disjoint U N := Finset.disjoint_left.mpr (fun _ hu => (mem_sdiff.mp hu).2)
  have cost (i) (hi : i∈J) := avoidance_conditional μ E near p pn small old U i (fun hu => (mem_sdiff.mp hu).2 (mem_inter.mp hi).2)
  have sum := sum_le_sum cost
  have fact : (∑ i∈J,2*p i*μ.real (avoids E U))=2*(∑ i∈J,p i)*μ.real (avoids E U) := by rw [←sum_mul,←mul_sum]
  rw [fact] at sum
  have bound := (sum_le_sum_of_subset_of_nonneg (show J⊆N from inter_subset_right) (fun i _ _ => pn i)).trans localMass
  have cover : avoids E U ⊆ avoids E T ∪ (⋃ j∈J,E j ∩ avoids E U) := by
    intro w h
    by_cases ok : w∈avoids E T
    · exact Or.inl ok
    · right
      change ¬∀ j∈T,w∉E j at ok
      push_neg at ok
      obtain ⟨k,hk,bad⟩ := ok
      have touch : k∈N := by by_contra no; exact h k (mem_sdiff.mpr ⟨hk,no⟩) bad
      exact Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨mem_inter.mpr ⟨hk,touch⟩,bad,h⟩⟩
  have pay := (measureReal_mono (μ:=μ) cover).trans ((measureReal_union_le _ _).trans
    (add_le_add_left (measureReal_biUnion_finset_le J (fun j => E j ∩ avoids E U)) _))
  have ratio : μ.real (avoids E U)≤2*μ.real (avoids E T) := by
    nlinarith only [pay,sum,mul_le_mul_of_nonneg_right bound (measureReal_nonneg (μ:=μ) (s:=avoids E U))]
  have shrink : B∩avoids E T⊆B∩avoids E U := fun _ h => ⟨h.1,fun j hj => h.2 j (sub hj)⟩
  exact (measureReal_mono shrink).trans ((free U disj).trans ((mul_le_mul_of_nonneg_left ratio cn).trans_eq (by ring)))
end GTAll.Enumeration
