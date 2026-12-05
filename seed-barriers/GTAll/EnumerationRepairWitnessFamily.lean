import GTAll.EnumerationOriginalConditionalCylinder
namespace GTAll.Enumeration
open Finset GTAll.Pairing MeasureTheory
open scoped Classical
variable {E V : Type*} [Fintype E] [DecidableEq E]

/-- Union bound for actual switch-repair certificates under an arbitrary
prior avoidance history, with the k original paired edges kept together. -/
theorem original_locked_pattern_family [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) {Δ : ℕ} (one : 1≤Δ) (cap : ∀ x,(ports owner x).card≤Δ) (sparse : 2560*Δ^2≤Fintype.card E)
    (T : Finset (DefectIndex E)) {J : Type*} (pool : Finset J) (pattern : J → Finset (E × E)) (k : ℕ) (short : k≤4)
    (bad : Set (Perfect E))
    (witness : ∀ f∈bad,∃ j∈pool,nonoverlappingPairs (pattern j) ∧ (pattern j).card=k ∧ f∈pairingCylinder (pattern j)) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    P.real (bad∩avoids (defect owner) T)≤
      pool.card*(2*(2/(Fintype.card E:ℝ))^k)*P.real (avoids (defect owner) T) := by
  intro P
  let G := avoids (defect owner) T
  let tests := pool.filter (fun j => nonoverlappingPairs (pattern j) ∧ (pattern j).card=k)
  let Evt (j : J) := pairingCylinder (pattern j)∩G
  have cover : bad∩G ⊆ ⋃ j∈tests,Evt j := by
    rintro f ⟨h,old⟩
    obtain ⟨j,hj,valid,sz,yes⟩ := witness f h
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨mem_filter.mpr ⟨hj,valid,sz⟩,yes,old⟩⟩
  let c := 2*(2/(Fintype.card E:ℝ))^k*P.real G
  have bound (j : J) (hj : j∈tests) : P.real (Evt j)≤c := by
    have ok := (mem_filter.mp hj).2
    have realPrice := short_pairing_cylinder_under_any_history owner one cap sparse T (pattern j) ok.1 (ok.2 ▸ short)
    simpa only [ok.2] using realPrice
  have size : (tests.card:ℝ)≤pool.card := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have nonneg : 0≤c := by dsimp only [c]; positivity
  calc P.real (bad∩G) ≤ ∑ j∈tests,P.real (Evt j) := (measureReal_mono cover).trans (measureReal_biUnion_finset_le _ _)
       _ ≤ ∑ _j∈tests,c := sum_le_sum bound
       _ = (tests.card:ℝ)*c := by simp
       _ ≤ (pool.card:ℝ)*c := mul_le_mul_of_nonneg_right size nonneg
       _ = _ := by dsimp only [c]; ring

/-- Conditional probability for a specified stub to be matched into an
arbitrary labelled port pool. In particular this prices all collisions with
the prescribed ends or with the vertices owning them. -/
theorem original_partner_pool_price [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) {Δ : ℕ} (one : 1≤Δ) (cap : ∀ x,(ports owner x).card≤Δ) (sparse : 2560*Δ^2≤Fintype.card E)
    (T : Finset (DefectIndex E)) (x : E) (pool : Finset E) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    P.real ({f : Perfect E | f.val x∈pool}∩avoids (defect owner) T)≤
      (4*pool.card/Fintype.card E)*P.real (avoids (defect owner) T) := by
  intro P
  let W (v : E) := ({(x,v)} : Finset (E × E))
  have witness (f : Perfect E) (h : f.val x∈pool) : ∃ j∈pool,nonoverlappingPairs (W j) ∧ (W j).card=1 ∧ f∈pairingCylinder (W j) := by
    refine ⟨f.val x,h,?_,card_singleton _,?_⟩
    · rintro z hz
      obtain rfl := mem_singleton.mp hz
      exact ⟨(f.property.moves x (mem_univ _)).symm,fun q hq ne => (ne (mem_singleton.mp hq)).elim⟩
    · intro z hz; obtain rfl := mem_singleton.mp hz; rfl
  apply (original_locked_pattern_family owner one cap sparse T pool W 1 (by decide) _ witness).trans_eq
  ring
end GTAll.Enumeration
