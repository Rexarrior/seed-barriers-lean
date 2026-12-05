import GTAll.EnumerationRepairPatternWitness
namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing
open scoped Classical
variable {E V : Type*} [Fintype E] [DecidableEq E]

/-- When the old partners of x and y are joined by a switch, a surviving
third edge could be parallel to the repair. Sum the actual three jointly
prescribed edges over pairs of ports with equal owners at each end. -/
theorem original_parallel_to_repair_price [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) {Δ : ℕ} (one : 1≤Δ) (cap : ∀ x,(ports owner x).card≤Δ) (sparse : 2560*Δ^2≤Fintype.card E)
    (T : Finset (DefectIndex E)) {x y : E} (xy : x≠y) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    let bad := {f : Perfect E | f.val x≠y ∧ ∃ u v,f.val u=v ∧ owner u=owner (f.val x) ∧ owner v=owner (f.val y) ∧
      s(u,v)≠s(x,f.val x) ∧ s(u,v)≠s(y,f.val y)}
    P.real (bad∩avoids (defect owner) T)≤(16*(Δ:ℝ)^2/Fintype.card E)*P.real (avoids (defect owner) T) := by
  intro P bad
  let pool := portPairs owner ×ˢ portPairs owner
  let W (j : (E × E) × (E × E)) : Finset (E × E) := {(x,j.1.1),(y,j.2.1),(j.1.2,j.2.2)}
  have witness (f : Perfect E) (h : f∈bad) :
      ∃ j∈pool,nonoverlappingPairs (W j) ∧ (W j).card=3 ∧ f∈pairingCylinder (W j) := by
    obtain ⟨notPair,u,v,edges,ou,ov,nA,nB⟩ := h
    exact ⟨((f.val x,u),(f.val y,v)),original_parallel_pattern_witness owner xy f notPair edges ou ov nA nB⟩
  have price := original_locked_pattern_family owner one cap sparse T pool W 3 (by decide) bad witness
  have cnt := (pool_sizes owner cap).1
  have size : (pool.card:ℝ)≤(Fintype.card E*(Δ:ℝ))^2 := by
    change (((portPairs owner ×ˢ portPairs owner).card:ℕ):ℝ)≤_
    rw [card_product,Nat.cast_mul,pow_two]
    exact mul_self_le_mul_self (by positivity) (by exact_mod_cast cnt)
  have nz : (Fintype.card E:ℝ)≠0 := by
    have := Nat.one_le_pow 2 Δ one
    exact_mod_cast (by omega : Fintype.card E≠0)
  apply price.trans
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  calc _ ≤ _ := mul_le_mul_of_nonneg_right size (by positivity : 0≤2*(2/(Fintype.card E:ℝ))^3)
       _ = _ := by field_simp; ring
end GTAll.Enumeration
