import GTAll.EnumerationLoopSwitchDamage
import GTAll.EnumerationRepairParallelPrice
import GTAll.EnumerationForcingLoss
namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing
open scoped Classical

/-- Correct leading coefficient in the conditional probability of every
canonical loop, uniformly over *all* previously tested canonical loops or
parallel pairs. The O(Δ²/L) relative loss comes from actual switch damage. -/
theorem canonical_loop_conditional_lower {E V : Type*} [Fintype E] [LinearOrder E] [LinearOrder V]
    [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) {Δ : ℕ} (one : 1≤Δ) (cap : ∀ x,(ports owner x).card≤Δ) (sparse : 2560*Δ^2≤Fintype.card E)
    {x y : E} (forward : x<y) (loop : owner x=owner y) (T : Finset (DefectIndex E))
    (canon : T⊆canonicalWitnesses owner) (outside : .inl (x,y)∉T) :
    let L := (Fintype.card E:ℝ)
    let G := avoids (defect owner) T
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    (1-24*(Δ:ℝ)^2/L)/(L-1)*P.real G≤P.real (defect owner (.inl (x,y)) ∩ G) := by
  intro L G P
  let B := {g : Perfect E | g.val x=y}
  let A := {u : E // u≠x}
  letI : Nonempty A := ⟨⟨y,forward.ne.symm⟩⟩
  let e := forceEquiv x y forward.ne
  let l := {f : Perfect E | f.val x≠y ∧ owner (f.val x)=owner (f.val y)}
  let d := {f : Perfect E | f.val x≠y ∧ ∃ u v,f.val u=v ∧ owner u=owner (f.val x) ∧ owner v=owner (f.val y) ∧
    s(u,v)≠s(x,f.val x) ∧ s(u,v)≠s(y,f.val y)}
  have cover : {f : Perfect E | f∈G ∧ (e f).1.val∉G}⊆(l∩G)∪(d∩G) := by
    rintro f ⟨good,broke⟩
    obtain ⟨fresh,h⟩ := original_loop_switch_damage owner forward loop T canon outside f good broke
    exact h.elim (fun i => Or.inl ⟨⟨fresh,i⟩,good⟩) (fun i => Or.inr ⟨⟨fresh,i⟩,good⟩)
  have first := partner_owner_collision_price owner one cap sparse T forward.ne
  have second := original_parallel_to_repair_price owner one cap sparse T forward.ne
  have m := (measureReal_mono (μ:=P) cover).trans ((measureReal_union_le _ _).trans (add_le_add first second))
  have d1 : 1≤(Δ:ℝ) := by exact_mod_cast one
  have grow : (Δ:ℝ)≤(Δ:ℝ)^2 := by nlinarith only [mul_nonneg (by positivity : 0≤(Δ:ℝ)) (sub_nonneg.mpr d1)]
  have damage : P.real {f : Perfect E | f∈G ∧ (e f).1.val∉G}≤(24*(Δ:ℝ)^2/L)*P.real G := by
    apply m.trans
    rw [←add_mul,←add_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [grow]) (Nat.cast_nonneg _)) measureReal_nonneg
  have price := forcing_lower_after_damage B G e (24*(Δ:ℝ)^2/L) damage
  have many : 1≤Fintype.card E := by have := Nat.one_le_pow 2 Δ one; omega
  have count : (Fintype.card A:ℝ)=L-1 := by
    simp [A,Fintype.card_subtype_compl,Nat.cast_sub many,L]
  have eq : defect owner (.inl (x,y))=B := by
    ext f
    simp [defect,admissible,constraints,B,forward.ne,loop]
  dsimp only [A] at count
  simp only [←Nat.card_eq_fintype_card] at price count
  rw [count] at price
  rw [eq]
  exact price
end GTAll.Enumeration
