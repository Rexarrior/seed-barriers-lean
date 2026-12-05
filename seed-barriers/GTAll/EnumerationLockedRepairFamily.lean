import GTAll.EnumerationPartnerOwnerCollision
namespace GTAll.Enumeration
open Finset GTAll.Pairing MeasureTheory
open scoped Classical
variable {E V : Type*} [Fintype E] [DecidableEq E]

/-- Keep a separately prescribed original edge in every witness of the
repair. Distinctness is on unordered edges, so both orientations of an
already locked edge are excluded from the extra factor. -/
theorem original_repair_price_with_locked_edge [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)]
    [DiscreteMeasurableSpace (Perfect E)] (owner : E → V) {Δ : ℕ} (one : 1≤Δ)
    (cap : ∀ x,(ports owner x).card≤Δ) (sparse : 2560*Δ^2≤Fintype.card E)
    (T : Finset (DefectIndex E)) {J : Type*} (pool : Finset J) (W : J → Finset (E × E)) (a b : E)
    (k : ℕ) (short : k+1≤4) (bad : Set (Perfect E))
    (witness : ∀ f∈bad,f.val a=b → ∃ j∈pool,nonoverlappingPairs (W j) ∧ (W j).card=k ∧
      f∈pairingCylinder (W j) ∧ ∀ z∈W j,s(z.1,z.2)≠s(a,b)) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    P.real (({f : Perfect E | f.val a=b}∩bad)∩avoids (defect owner) T)≤
      pool.card*(2*(2/(Fintype.card E:ℝ))^(k+1))*P.real (avoids (defect owner) T) := by
  intro P
  apply original_locked_pattern_family owner one cap sparse T pool (fun j => insert (a,b) (W j)) (k+1) short
  rintro f ⟨ab,damage⟩
  obtain ⟨j,hj,ok,num,matched,separate⟩ := witness f damage ab
  have nv : (a,b)∉W j := fun h => separate (a,b) h rfl
  have allPairs : f∈pairingCylinder (insert (a,b) (W j)) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ab
    · exact matched z hz
  refine ⟨j,hj,nonoverlap_of_actual_unoriented_pairs _ f allPairs ?_,by rw [card_insert_of_not_mem nv,num],allPairs⟩
  intro u hu v hv ne
  rcases mem_insert.mp hu with rfl | hu
  · rcases mem_insert.mp hv with rfl | hv
    · exact (ne rfl).elim
    · exact (separate v hv).symm
  rcases mem_insert.mp hv with rfl | hv
  · exact separate u hu
  have dis := (ok u hu).2 v hv ne.symm
  intro eq
  exact (Sym2.eq_iff.mp eq).elim (fun h => dis.1 h.1) (fun h => dis.2.1 h.1)
end GTAll.Enumeration
