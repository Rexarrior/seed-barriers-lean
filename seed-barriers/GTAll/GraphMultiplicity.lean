import GTAll.GraphPorts

namespace GTAll.GraphPorts

open Finset GTAll.Pairing GTAll.ClockQueue GTAll.Clocks
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
variable (owner : E → V) (G : SimpleGraph V)

omit [DecidableEq E] [Fintype V] [DecidableEq V] in
theorem matching_outgoing (f : Fiber owner G) : matching owner G (outgoing owner G f)=f := by
  apply Subtype.ext; funext x
  let P := outgoing owner G f
  let y := mateOf owner G P x
  have oy : owner y=owner (f.val x) := mate_owner owner G P x
  have back : owner (f.val y)=owner x := mate_destination owner G P x
  have invol := f.property.1.reverse x (mem_univ x)
  exact f.property.2.1.noParallel oy (back.trans (congrArg owner invol).symm)

omit [DecidableEq E] [Fintype V] [DecidableEq V] in
theorem outgoing_matching (P : Assignments owner G) : outgoing owner G (matching owner G P)=P := by
  funext i
  apply Equiv.ext
  intro x
  apply Subtype.ext
  exact (mate_owner owner G P x.val).trans (owner_congr owner G P x)

noncomputable def assignmentEquiv : Fiber owner G ≃ Assignments owner G :=
  ⟨outgoing owner G,matching owner G,matching_outgoing owner G,outgoing_matching owner G⟩

/-- Every simple labeled graph of the prescribed degree list is realized by
    exactly the product of the factorials of its labeled incident end counts. -/
theorem fiber_card [DecidableRel G.Adj] (deg : ∀ i,G.degree i=Fintype.card (Port owner i)) :
    Nat.card (Fiber owner G)=∏ i,(Fintype.card (Port owner i)).factorial := by
  classical
  have eq (i) : Nonempty (Port owner i ≃ G.neighborSet i) :=
    Fintype.card_eq.mp ((deg i).symm.trans (G.card_neighborSet_eq_degree i).symm)
  rw [Nat.card_congr (assignmentEquiv owner G),Nat.card_eq_fintype_card,Fintype.card_pi]
  exact prod_congr rfl (fun i _ => Fintype.card_equiv (eq i).some)

omit [Fintype V] in
/-- The sigma labeling of the original row clocks has exactly dᵢ ports at i. -/
theorem ports_count {n : ℕ} {d : V → ℕ} (idx : Fin n ≃ (Σ i,Fin (d i))) (i : V) :
    Fintype.card (Port (fun e => (idx e).1) i)=d i := by
  classical
  let e : Fin (d i) → Port (fun x => (idx x).1) i := fun j => ⟨idx.symm ⟨i,j⟩,congrArg Sigma.fst (idx.apply_symm_apply _)⟩
  have inj : Function.Injective e := by
    intro a b eq
    exact eq_of_heq (Sigma.mk.inj (idx.symm.injective (congrArg Subtype.val eq))).2
  have surj : Function.Surjective e := by
    rintro ⟨x,hx⟩
    obtain ⟨r,h⟩ := (show ∃ r,idx x=r from ⟨_,rfl⟩)
    obtain ⟨v,j⟩ := r
    change (idx x).1=i at hx
    rw [h] at hx
    change v=i at hx
    subst v
    exact ⟨j,Subtype.ext (idx.symm_apply_eq.mpr h.symm)⟩
  simpa using (Fintype.card_congr (Equiv.ofBijective e ⟨inj,surj⟩)).symm

end GTAll.GraphPorts
