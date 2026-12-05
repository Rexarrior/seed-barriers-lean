import GTAll.EnumerationShortCylinderDisjoint
import GTAll.EnumerationExternalAvoidance
import GTAll.LopsidedSimplicity
namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing
open scoped Classical
variable {E V : Type*} [Fintype E] [DecidableEq E]

private theorem endpoint_union_cost (owner : E → V) (S : Finset E) {c : ℝ}
    (bound : ∀ x : E,∑ j∈nearDefects owner (.inl (x,x)),defectCost owner j≤c) :
    (∑ j∈S.biUnion (fun x => nearDefects owner (.inl (x,x))),defectCost owner j)≤(S.card:ℝ)*c := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S outside ih =>
    let A := nearDefects owner (.inl (x,x))
    let B := S.biUnion (fun z => nearDefects owner (.inl (z,z)))
    rw [biUnion_insert,card_insert_of_not_mem outside,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    calc ∑ j∈A∪B,defectCost owner j ≤ (∑ j∈A∪B,defectCost owner j)+∑ j∈A∩B,defectCost owner j :=
           le_add_of_nonneg_right (sum_nonneg (fun j _ => cost_nonneg owner j))
         _ = (∑ j∈A,defectCost owner j)+∑ j∈B,defectCost owner j := sum_union_inter
         _ ≤ _ := (add_le_add (bound x) ih).trans_eq (add_comm _ _)

/-- Four-edge (or smaller) patterns in the original matching under any
specified history of forbidden loops and doubles. Conditioning need not avoid
the endpoints of the test pattern; impossible histories are included. -/
theorem short_pairing_cylinder_under_any_history [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)]
    [DiscreteMeasurableSpace (Perfect E)] (owner : E → V) {Δ : ℕ} (one : 1≤Δ)
    (cap : ∀ x,(ports owner x).card≤Δ) (sparse : 2560*Δ^2≤Fintype.card E)
    (T : Finset (DefectIndex E)) (W : Finset (E × E)) (regular : nonoverlappingPairs W) (short : W.card≤4) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    P.real (pairingCylinder W ∩ avoids (defect owner) T)≤
      2*(2/(Fintype.card E:ℝ))^W.card*P.real (avoids (defect owner) T) := by
  intro P
  let L := (Fintype.card E:ℝ)
  let N := (lockedEnds W).biUnion (fun x => nearDefects owner (.inl (x,x)))
  have d : 1≤(Δ:ℝ) := by exact_mod_cast one
  have d2 := Nat.one_le_pow 2 Δ one
  have many : 6≤Fintype.card E := by omega
  have Lp : 0<L := by dsimp only [L]; exact_mod_cast (by omega : 0<Fintype.card E)
  have large : 2560*(Δ:ℝ)^2≤L := by dsimp only [L]; exact_mod_cast sparse
  have sq : (Δ:ℝ)≤(Δ:ℝ)^2 := by nlinarith only [mul_nonneg (by positivity : 0≤(Δ:ℝ)) (sub_nonneg.mpr d)]
  have base (i : DefectIndex E) : (∑ j∈nearDefects owner i,defectCost owner j)≤1/32 :=
    (local_cost owner cap (by omega) i).trans ((div_le_iff₀ Lp).mpr (by linarith only [large,sq]))
  have localBound : (∑ j∈N,defectCost owner j)≤1/4 := by
    have exactCost := endpoint_union_cost owner (lockedEnds W) (fun x => base (.inl (x,x)))
    have count : ((lockedEnds W).card:ℝ)≤8 := by exact_mod_cast (by have := lockedEnds_card_le W; omega : (lockedEnds W).card≤8)
    exact exactCost.trans (by linarith only [count])
  apply external_event_lopsided_price P (defect owner) (nearDefects owner) (defectCost owner) (cost_nonneg owner)
    (fun i => (base i).trans (by norm_num)) (fun i T _ disj => matching_atom_bound owner many i T disj)
    (pairingCylinder W) N _ (by positivity) localBound _ T
  intro U disj
  apply disjoint_history_short_cylinder owner U W regular (by omega)
  intro z hz j hj good
  have off (e : E) (member : e∈lockedEnds W) : e∉ends j := by
    intro hit
    have near : j∈nearDefects owner (.inl (e,e)) := mem_filter.mpr ⟨mem_univ _,good,fun no =>
      Finset.disjoint_left.mp no (by simp [ends]) hit⟩
    exact Finset.disjoint_left.mp disj hj (mem_biUnion.mpr ⟨e,member,near⟩)
  exact ⟨off _ (locked_left hz),off _ (locked_right hz)⟩
end GTAll.Enumeration
