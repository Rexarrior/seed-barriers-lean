import GTAll.GraphMultiplicity

namespace GTAll.GraphPorts
open Finset GTAll.Pairing GTAll.Clocks GTAll.ClockQueue

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
variable (owner : E → V)

abbrev DegreeGraphs := {G : SimpleGraph V // ∀ i,Nat.card (G.neighborSet i)=Fintype.card (Port owner i)}
abbrev SimpleFunctions := {f : E → E // Mate univ f ∧ SimpleEnds owner f}

def graphOf (f : SimpleFunctions owner) := matchGraph owner f.val f.property.1 f.property.2

omit [DecidableEq E] [Fintype V] in
theorem graph_degree (f : SimpleFunctions owner) (i : V) :
    Nat.card ((graphOf owner f).neighborSet i)=Fintype.card (Port owner i) := by
  let p : Fiber owner (graphOf owner f) := ⟨f.val,f.property.1,f.property.2,fun _ _ => Iff.rfl⟩
  exact (Nat.card_congr (outgoing owner _ p i)).symm.trans Nat.card_eq_fintype_card

noncomputable def splitGraph :
    SimpleFunctions owner ≃ (Σ G : DegreeGraphs owner,Fiber owner G.val) where
  toFun f := ⟨⟨graphOf owner f,graph_degree owner f⟩,⟨f.val,f.property.1,f.property.2,fun _ _ => Iff.rfl⟩⟩
  invFun p := ⟨p.2.val,p.2.property.1,p.2.property.2.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨G,deg⟩,⟨f,m,s,adj⟩⟩
    have h : matchGraph owner f m s=G := by
      ext i j; exact (adj i j).symm
    subst G; rfl

theorem simple_card :
    Nat.card (SimpleFunctions owner)=Nat.card (DegreeGraphs owner)*(∏ i,(Fintype.card (Port owner i)).factorial) := by
  classical
  letI : Fintype (DegreeGraphs owner) := Fintype.ofFinite _
  letI (G : DegreeGraphs owner) : Fintype (Fiber owner G.val) := by unfold Fiber; infer_instance
  rw [Nat.card_congr (splitGraph owner),Nat.card_eq_fintype_card,Fintype.card_sigma]
  have each (G : DegreeGraphs owner) : Fintype.card (Fiber owner G.val)=∏ i,(Fintype.card (Port owner i)).factorial := by
    rw [←Nat.card_eq_fintype_card]
    apply fiber_card
    intro i; rw [←SimpleGraph.card_neighborSet_eq_degree,←Nat.card_eq_fintype_card]
    exact G.property i
  simp_rw [each]; simp [Nat.card_eq_fintype_card]

end GTAll.GraphPorts
