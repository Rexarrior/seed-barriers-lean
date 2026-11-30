import GTAll.EnumerationInternalPairExtraction
namespace GTAll.Prescribed
open scoped Classical
open Finset MeasureTheory GTAll.Pairing GTAll.Enumeration

/-- Finite union bound on the actual d-regular configuration pairing.
A vertex subset is shared across all its incident stubs, so the entropy
factor counts m-element vertex subsets rather than independent ends. -/
theorem regular_internal_witness_price (n d m k : ℕ) (room : 2*k≤m*d)
    [Nonempty (Perfect (Fin n × Fin d))] [MeasurableSpace (Perfect (Fin n × Fin d))]
    [DiscreteMeasurableSpace (Perfect (Fin n × Fin d))] :
    let P := (PMF.uniformOfFintype (Perfect (Fin n × Fin d))).toMeasure
    let U (X : Finset (Fin n)) := X ×ˢ (univ : Finset (Fin d))
    let dense (X : Finset (Fin n)) := {f : Perfect (Fin n × Fin d) | 2*k≤((U X).filter (fun x => (f.val x).1∈X)).card}
    P.real {f | ∃ X : Finset (Fin n),X.card=m ∧ f∈dense X} ≤
      (n.choose m:ℝ)*((m*d).choose (2*k):ℝ)*(((2*k:ℕ):ℝ)/((n:ℝ)*d))^k := by
  classical
  intro P U dense
  let F := (univ : Finset (Fin n)).powersetCard m
  have union : {f | ∃ X : Finset (Fin n),X.card=m ∧ f∈dense X} = ⋃ X∈F,dense X := by
    ext f
    simp only [F,mem_powersetCard,subset_univ,true_and,Set.mem_setOf_eq,Set.mem_iUnion,exists_prop]
  have each (X : Finset (Fin n)) (hX : X∈F) : P.real (dense X) ≤
      ((m*d).choose (2*k):ℝ)*(((2*k:ℕ):ℝ)/((n:ℝ)*d))^k := by
    have size : (U X).card=m*d := by simp [U,(mem_powersetCard.mp hX).2]
    have est := original_internal_stub_count_price (U X) k (size.symm ▸ room)
    simpa only [dense,U,mem_product,mem_univ,and_true,size,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using est
  rw [union]
  apply (measureReal_biUnion_finset_le F dense).trans
  refine (sum_le_sum each).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,F,card_powersetCard,card_univ,Fintype.card_fin]
  ring
end GTAll.Prescribed
