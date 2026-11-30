import GTAll.EnumerationLockedRepairFamily
import GTAll.EnumerationRepairPatternWitness
namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing
open scoped Classical
variable {E V : Type*} [Fintype E] [DecidableEq E]

/-- The original four-edge cylinder joining a protected pair and a third
surviving edge parallel to the repair. If the third edge coincides with the
protected pair, that separate event can instead be priced by a partner pool. -/
theorem original_locked_parallel_to_repair_price [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) {Δ : ℕ} (one : 1≤Δ) (cap : ∀ x,(ports owner x).card≤Δ) (sparse : 2560*Δ^2≤Fintype.card E)
    (T : Finset (DefectIndex E)) {a b x y : E} (xy : x≠y) (xa : x≠a) (xb : x≠b) (ya : y≠a) (yb : y≠b) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    let bad := {f : Perfect E | f.val x≠y ∧ ∃ u v,f.val u=v ∧ owner u=owner (f.val x) ∧ owner v=owner (f.val y) ∧
      s(u,v)≠s(x,f.val x) ∧ s(u,v)≠s(y,f.val y) ∧ s(u,v)≠s(a,b)}
    P.real (({f : Perfect E | f.val a=b}∩bad)∩avoids (defect owner) T)≤
      (32*(Δ:ℝ)^2/(Fintype.card E:ℝ)^2)*P.real (avoids (defect owner) T) := by
  intro P bad
  let pool := portPairs owner ×ˢ portPairs owner
  let W (j : (E × E) × (E × E)) : Finset (E × E) := {(x,j.1.1),(y,j.2.1),(j.1.2,j.2.2)}
  have witness (f : Perfect E) (h : f∈bad) (_ : f.val a=b) :
      ∃ j∈pool,nonoverlappingPairs (W j) ∧ (W j).card=3 ∧ f∈pairingCylinder (W j) ∧ ∀ z∈W j,s(z.1,z.2)≠s(a,b) := by
    obtain ⟨newPair,u,v,e,ou,ov,nx,ny,other⟩ := h
    let j := ((f.val x,u),(f.val y,v))
    obtain ⟨inPool,disjoint,num,matched⟩ := original_parallel_pattern_witness owner xy f newPair e ou ov nx ny
    refine ⟨j,inPool,disjoint,num,matched,?_⟩
    intro z hz
    simp only [W,j,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact fun eq => (Sym2.eq_iff.mp eq).elim (fun h => xa h.1) (fun h => xb h.1)
    · exact fun eq => (Sym2.eq_iff.mp eq).elim (fun h => ya h.1) (fun h => yb h.1)
    · exact other
  have cost := original_repair_price_with_locked_edge owner one cap sparse T pool W a b 3 (by decide) bad witness
  have cnt := (pool_sizes owner cap).1
  have sz : (pool.card:ℝ)≤(Fintype.card E*(Δ:ℝ))^2 := by
    change (((portPairs owner ×ˢ portPairs owner).card:ℕ):ℝ)≤_
    rw [card_product,Nat.cast_mul,pow_two]
    exact mul_self_le_mul_self (by positivity) (by exact_mod_cast cnt)
  have nz : (Fintype.card E:ℝ)≠0 := by
    have := Nat.one_le_pow 2 Δ one
    exact_mod_cast (by omega : Fintype.card E≠0)
  apply cost.trans
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  calc _ ≤ _ := mul_le_mul_of_nonneg_right sz (by positivity : 0≤2*(2/(Fintype.card E:ℝ))^(3+1))
       _ = _ := by field_simp; ring
end GTAll.Enumeration
