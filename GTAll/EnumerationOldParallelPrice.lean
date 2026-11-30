import GTAll.EnumerationLockedRepairFamily
namespace GTAll.Enumeration
open Finset GTAll.Pairing MeasureTheory
open scoped Classical
variable {E V : Type*} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
private theorem one_old_edge (f : Perfect E) {u v : E} (matched : f.val u=v) :
    nonoverlappingPairs {(u,v)} ∧
      ({(u,v)} : Finset (E × E)).card=1 ∧ f∈pairingCylinder {(u,v)} := by
  refine ⟨?_,card_singleton _,?_⟩
  · intro z hz
    obtain rfl := mem_singleton.mp hz
    exact ⟨fun eq => f.property.moves u (mem_univ _) (matched.trans eq.symm),
      fun q h ne => (ne (mem_singleton.mp h)).elim⟩
  · intro z hz
    obtain rfl := mem_singleton.mp hz
    exact matched

/-- Cost of an original edge between two specified owner classes, under
the entire earlier avoidance history. The free labels are selected in the
two actual port fibres, including heterogeneous and isolated vertices. -/
theorem original_old_parallel_price [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)]
    [DiscreteMeasurableSpace (Perfect E)] (owner : E → V) {Δ : ℕ} (one : 1≤Δ)
    (cap : ∀ x,(ports owner x).card≤Δ) (sparse : 2560*Δ^2≤Fintype.card E)
    (T : Finset (DefectIndex E)) (x y : E) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    let bad := {f : Perfect E | ∃ u v,f.val u=v ∧ owner u=owner x ∧ owner v=owner y}
    P.real (bad∩avoids (defect owner) T)≤(4*(Δ:ℝ)^2/Fintype.card E)*P.real (avoids (defect owner) T) := by
  intro P bad
  let pool := ports owner x ×ˢ ports owner y
  let W (j : E × E) : Finset (E × E) := {j}
  have w (f : Perfect E) (h : f∈bad) : ∃ j∈pool,nonoverlappingPairs (W j) ∧ (W j).card=1 ∧ f∈pairingCylinder (W j) := by
    obtain ⟨u,v,edge,ox,oy⟩ := h
    exact ⟨(u,v),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,ox⟩,mem_filter.mpr ⟨mem_univ _,oy⟩⟩,one_old_edge f edge⟩
  have price := original_locked_pattern_family owner one cap sparse T pool W 1 (by decide) bad w
  have sz : (pool.card:ℝ)≤(Δ:ℝ)^2 := by
    exact_mod_cast (show pool.card≤Δ^2 by dsimp [pool]; rw [card_product,pow_two]; exact Nat.mul_le_mul (cap x) (cap y))
  apply price.trans
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  calc _ ≤ _ := mul_le_mul_of_nonneg_right sz (by positivity : 0≤2*(2/(Fintype.card E:ℝ))^1)
       _ = _ := by ring

/-- On the fibre of the first prescribed edge, the target's other parallel
edges cost a further factor of order Δ²/L. The certain protected edge is
removed by comparing unordered matching edges. -/
theorem original_other_parallel_with_lock_price [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)]
    [DiscreteMeasurableSpace (Perfect E)] (owner : E → V) {Δ : ℕ} (one : 1≤Δ)
    (cap : ∀ x,(ports owner x).card≤Δ) (sparse : 2560*Δ^2≤Fintype.card E)
    (T : Finset (DefectIndex E)) (x y a b : E) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    let bad := {f : Perfect E | ∃ u v,f.val u=v ∧ owner u=owner x ∧ owner v=owner y ∧ s(u,v)≠s(a,b)}
    P.real (({f : Perfect E | f.val a=b}∩bad)∩avoids (defect owner) T)≤
      (8*(Δ:ℝ)^2/(Fintype.card E:ℝ)^2)*P.real (avoids (defect owner) T) := by
  intro P bad
  let pool := ports owner x ×ˢ ports owner y
  let W (j : E × E) : Finset (E × E) := {j}
  have w (f : Perfect E) (h : f∈bad) (_ : f.val a=b) : ∃ j∈pool,nonoverlappingPairs (W j) ∧
      (W j).card=1 ∧ f∈pairingCylinder (W j) ∧ ∀ z∈W j,s(z.1,z.2)≠s(a,b) := by
    obtain ⟨u,v,edge,ox,oy,distinct⟩ := h
    obtain ⟨valid,sz,yes⟩ := one_old_edge f edge
    refine ⟨(u,v),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,ox⟩,mem_filter.mpr ⟨mem_univ _,oy⟩⟩,valid,sz,yes,?_⟩
    intro z hz
    obtain rfl := mem_singleton.mp hz
    exact distinct
  have price := original_repair_price_with_locked_edge owner one cap sparse T pool W a b 1 (by decide) bad w
  have sz : (pool.card:ℝ)≤(Δ:ℝ)^2 := by
    exact_mod_cast (show pool.card≤Δ^2 by dsimp [pool]; rw [card_product,pow_two]; exact Nat.mul_le_mul (cap x) (cap y))
  apply price.trans
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  calc _ ≤ _ := mul_le_mul_of_nonneg_right sz (by positivity : 0≤2*(2/(Fintype.card E:ℝ))^(1+1))
       _ = _ := by ring
end GTAll.Enumeration
