import GTAll.EnumerationLoopIntersections
namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing
open scoped Classical

/-- Finite Bonferroni price with one uniform bound for distinct pairs,
valid under the original probability law; no independence is needed. -/
theorem witness_union_second_price {X I : Type*} [MeasurableSpace X] [DecidableEq I]
    (P : Measure X) [IsProbabilityMeasure P] (A : I → Set X) (am : ∀ i,MeasurableSet (A i))
    {J : ℝ} (jn : 0≤J) (pair : ∀ i j,i≠j → P.real (A i∩A j)≤J) (s : Finset I) :
    0≤(∑ i∈s,P.real (A i))-P.real (⋃ i∈s,A i) ∧
    (∑ i∈s,P.real (A i))-P.real (⋃ i∈s,A i)≤((s.card:ℝ)^2/2)*J := by
  classical
  refine ⟨sub_nonneg.mpr (measureReal_biUnion_finset_le s A),?_⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s fresh ih =>
    let U := ⋃ j∈s,A j
    have eq := measureReal_union_add_inter' (μ:=P) (s:=A i) (t:=U) (am i)
    have cover : A i∩U⊆⋃ j∈s,A i∩A j := by
      rintro x ⟨hx,jh⟩
      obtain ⟨j,jh⟩ := Set.mem_iUnion.mp jh
      obtain ⟨js,hit⟩ := Set.mem_iUnion.mp jh
      exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨js,hx,hit⟩⟩
    have price := (measureReal_mono (μ:=P) cover).trans (measureReal_biUnion_finset_le s (fun j => A i∩A j))
    have cap : (∑ j∈s,P.real (A i∩A j))≤(s.card:ℝ)*J := (sum_le_sum (fun j hj => pair i j
      (fun h => fresh (h.symm ▸ hj)))).trans_eq (by simp)
    have inserted : (⋃ j∈insert i s,A j)=A i∪U := by ext x; simp [U]
    rw [sum_insert fresh,inserted,card_insert_of_not_mem fresh,Nat.cast_add,Nat.cast_one]
    change (∑ j∈s,P.real (A j))-P.real U≤_ at ih
    nlinarith only [ih,eq,price.trans cap,jn]

/-- Direct second-order control of the probability that any of a finite
family of candidate stub pairs appears. Sites may overlap arbitrarily. -/
theorem original_loop_site_probability {E : Type*} [Fintype E] [LinearOrder E]
    [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (s : Finset (E×E)) (sorted : ∀ x∈s,x.1<x.2) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    let L₁ : ℝ := (Fintype.card E-1:ℕ)
    let L₃ : ℝ := (Fintype.card E-3:ℕ)
    let seen := {f : Perfect E | ∃ x∈s,f.val x.1=x.2}
    0≤s.card/L₁-P.real seen ∧ s.card/L₁-P.real seen≤(s.card:ℝ)^2/(2*L₃*L₁) := by
  classical
  intro P L₁ L₃ seen
  let A (i : ↥s) := {f : Perfect E | f.val i.val.1=i.val.2}
  let J := 1/(L₃*L₁)
  have jn : 0≤J := by dsimp only [J,L₃,L₁]; positivity
  have single (i : ↥s) : P.real (A i)=1/L₁ := exact_single_pair (sorted i i.property).ne
  have pair (i j : ↥s) (ne : i≠j) : P.real (A i∩A j)≤J :=
    ordered_pair_intersection_price (sorted i i.property) (sorted j j.property) (fun h => ne (Subtype.ext h))
  have raw := witness_union_second_price P A (fun _ => MeasurableSet.of_discrete) jn pair univ
  have equal : (⋃ i∈(univ : Finset ↥s),A i)=seen := by
    ext f
    simp only [mem_univ,Set.iUnion_true,Set.mem_iUnion,seen,Set.mem_setOf_eq,A]
    exact ⟨fun ⟨i,hi⟩ => ⟨i,i.property,hi⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  rw [equal] at raw
  simp only [single,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one_div] at raw
  exact ⟨raw.1,raw.2.trans_eq (by dsimp only [J]; ring)⟩
end GTAll.Enumeration
