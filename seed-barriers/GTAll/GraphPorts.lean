import GTAll.MatchingGraph
import Mathlib.Data.Fintype.Perm

namespace GTAll.GraphPorts

open Finset GTAll.Pairing GTAll.Clocks GTAll.ClockQueue

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
variable (owner : E → V) (G : SimpleGraph V)

/-- The fibre through a specified labeled graph, in the same mate-function
    representation used by the actual uniform completed clock pairing. -/
def Fiber := {f : E → E // Mate univ f ∧ SimpleEnds owner f ∧
    ∀ i j,G.Adj i j ↔ ∃ e,owner e=i ∧ owner (f e)=j}

abbrev Port (i : V) := {e : E // owner e=i}
abbrev Assignments := ∀ i,Port owner i ≃ G.neighborSet i

noncomputable def outgoing (f : Fiber owner G) (i : V) : Port owner i ≃ G.neighborSet i := by
  let p := fun x : Port owner i => (⟨owner (f.val x.val),(f.property.2.2 _ _).mpr ⟨x.val,x.property,rfl⟩⟩ : G.neighborSet i)
  apply Equiv.ofBijective p
  constructor
  · intro e e' eq
    exact Subtype.ext (f.property.2.1.noParallel (e.property.trans e'.property.symm) (congrArg Subtype.val eq))
  · intro j
    obtain ⟨e,ei,ej⟩ := (f.property.2.2 i j.val).mp j.property
    exact ⟨⟨e,ei⟩,Subtype.ext ej⟩

def ownPort (x : E) : Port owner (owner x) := ⟨x,rfl⟩

def neighborOf (P : Assignments owner G) (x : E) := P (owner x) (ownPort owner x)

def mateOf (P : Assignments owner G) (x : E) : E :=
  let j := neighborOf owner G P x
  ((P j.val).symm ⟨owner x,G.symm j.property⟩).val

section Local
omit [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

theorem mate_owner (P : Assignments owner G) (x : E) :
    owner (mateOf owner G P x)=(neighborOf owner G P x).val :=
  ((P _).symm ⟨owner x,G.symm (neighborOf owner G P x).property⟩).property

theorem owner_congr (P : Assignments owner G) {v : V} (p : Port owner v) :
    (neighborOf owner G P p.val).val=(P v p).val := by
  rcases p with ⟨e,rfl⟩; rfl

theorem mate_destination (P : Assignments owner G) (x : E) :
    (neighborOf owner G P (mateOf owner G P x)).val=owner x := by
  let j := neighborOf owner G P x
  let u : G.neighborSet j.val := ⟨owner x,G.symm j.property⟩
  let port := (P j.val).symm u
  change (neighborOf owner G P port.val).val=owner x
  rw [owner_congr owner G P port]
  exact congrArg Subtype.val ((P j.val).apply_symm_apply u)

theorem destination_injective (P : Assignments owner G) {x y : E}
    (same : owner x=owner y) (dest : (neighborOf owner G P x).val=(neighborOf owner G P y).val) : x=y := by
  let i := owner x
  let a : Port owner i := ⟨x,rfl⟩
  let b : Port owner i := ⟨y,same.symm⟩
  have eq : P i a=P i b := Subtype.ext ((owner_congr owner G P a).symm.trans (dest.trans (owner_congr owner G P b)))
  exact congrArg Subtype.val ((P i).injective eq)

end Local

noncomputable def matching (P : Assignments owner G) : Fiber owner G := by
  let f := mateOf owner G P
  have own := mate_owner owner G P
  have dest := mate_destination owner G P
  have mat : Mate univ f := by
    refine ⟨fun _ _ => mem_univ _,?_,?_⟩
    · rintro x _ eq
      have h := (own x).symm.trans (congrArg owner eq)
      exact G.loopless _ (h ▸ (neighborOf owner G P x).property)
    · intro x _
      exact destination_injective owner G P ((own (f x)).trans (dest x)) ((dest (f x)).trans (own x))
  have simple : SimpleEnds owner f := by
    constructor
    · intro x eq
      have loop := eq.trans (own x)
      exact G.loopless _ (loop.symm ▸ (neighborOf owner G P x).property)
    · intro x y eq mates
      exact destination_injective owner G P eq ((own x).symm.trans (mates.trans (own y)))
  refine ⟨f,mat,simple,?_⟩
  intro i j
  constructor
  · intro adj
    let v : G.neighborSet i := ⟨j,adj⟩
    let p := (P i).symm v
    exact ⟨p.val,p.property,(own p.val).trans ((owner_congr owner G P p).trans (congrArg Subtype.val ((P i).apply_symm_apply v)))⟩
  · rintro ⟨x,rfl,rfl⟩
    rw [show owner (f x)=(neighborOf owner G P x).val from own x]
    exact (neighborOf owner G P x).property

end GTAll.GraphPorts
