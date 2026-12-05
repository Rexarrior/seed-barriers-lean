import GTAll.EnumerationRepairWitnessFamily
namespace GTAll.Enumeration
open Finset GTAll.Pairing MeasureTheory
open scoped Classical
variable {E V : Type*} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
/-- On an actual matching, two distinct ordered constraints cannot overlap
unless they are the two orientations of exactly the same pair. -/
theorem nonoverlap_of_actual_unoriented_pairs (W : Finset (E × E)) (f : Perfect E)
    (matched : f∈pairingCylinder W)
    (different : ∀ a∈W,∀ b∈W,a≠b → s(a.1,a.2)≠s(b.1,b.2)) : nonoverlappingPairs W := by
  intro a ha
  have fa := matched a ha
  have af : f.val a.2=a.1 := fa ▸ f.property.reverse a.1 (mem_univ _)
  refine ⟨fun eq => f.property.moves a.1 (mem_univ _) (fa.trans eq.symm),?_⟩
  intro b hb ba
  have fb := matched b hb
  have bf : f.val b.2=b.1 := fb ▸ f.property.reverse b.1 (mem_univ _)
  have ne := different a ha b hb ba.symm
  refine ⟨?_,?_,?_,?_⟩
  · intro eq
    have eq' := fa.symm.trans ((congrArg f.val eq).trans fb)
    exact ne (by rw [eq,eq'])
  · intro eq
    have eq' := fa.symm.trans ((congrArg f.val eq).trans bf)
    exact ne (by rw [eq,eq']; exact Sym2.eq_swap)
  · intro eq
    have eq' := af.symm.trans ((congrArg f.val eq).trans fb)
    exact ne (by rw [eq,eq']; exact Sym2.eq_swap)
  · intro eq
    have eq' := af.symm.trans ((congrArg f.val eq).trans bf)
    exact ne (by rw [eq,eq'])

/-- Conditional collision of the owners of the two old partners. The case
where x,y already form a pair is separated before requesting two edges. -/
theorem partner_owner_collision_price [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) {Δ : ℕ} (one : 1≤Δ) (cap : ∀ x,(ports owner x).card≤Δ) (sparse : 2560*Δ^2≤Fintype.card E)
    (T : Finset (DefectIndex E)) {x y : E} (xy : x≠y) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    P.real ({f : Perfect E | f.val x≠y ∧ owner (f.val x)=owner (f.val y)}∩avoids (defect owner) T)≤
      (8*Δ/Fintype.card E)*P.real (avoids (defect owner) T) := by
  intro P
  let G := avoids (defect owner) T
  let F := {f : Perfect E | f.val x≠y ∧ owner (f.val x)=owner (f.val y)}
  let W (z : E × E) : Finset (E × E) := {(x,z.1),(y,z.2)}
  have witness (f : Perfect E) (h : f∈F) :
      ∃ j∈portPairs owner,nonoverlappingPairs (W j) ∧ (W j).card=2 ∧ f∈pairingCylinder (W j) := by
    let j := (f.val x,f.val y)
    have ne : (x,f.val x)≠(y,f.val y) := fun eq => xy (congrArg Prod.fst eq)
    have pair : f∈pairingCylinder (W j) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · rfl
      · obtain rfl := mem_singleton.mp hz; rfl
    have distinct : s(x,f.val x)≠s(y,f.val y) := by
      intro eq
      rcases Sym2.eq_iff.mp eq with ⟨e,_⟩ | ⟨_,e⟩
      · exact xy e
      · exact h.1 e
    refine ⟨j,(pair_iff owner _ _).mpr h.2,nonoverlap_of_actual_unoriented_pairs _ f pair ?_,
      card_eq_two.mpr ⟨_,_,ne,rfl⟩,pair⟩
    intro a ha b hb ab
    simp only [W,j,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (ab rfl).elim
    · exact distinct
    · exact distinct.symm
    · exact (ab rfl).elim
  have bound := original_locked_pattern_family owner one cap sparse T (portPairs owner) W 2 (by decide) F witness
  have count : ((portPairs owner).card:ℝ)≤Fintype.card E*(Δ:ℝ) := by exact_mod_cast (pool_sizes owner cap).1
  have npos : (Fintype.card E:ℝ)≠0 := by
    have := Nat.one_le_pow 2 Δ one
    exact_mod_cast (by omega : Fintype.card E≠0)
  apply bound.trans
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  calc _ ≤ _ := mul_le_mul_of_nonneg_right count (by positivity : 0≤2*(2/(Fintype.card E:ℝ))^2)
       _ = _ := by field_simp; ring
end GTAll.Enumeration
