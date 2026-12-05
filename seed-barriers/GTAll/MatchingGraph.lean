import GTAll.ClockQueue
import GTAll.SimpleAssignment
import GTAll.Closure

namespace GTAll.ClockQueue

open Finset GTAll.Pairing

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

def matchGraph (owner : E → V) (f : E → E) (mate : Mate univ f) (simple : GTAll.Clocks.SimpleEnds owner f) : SimpleGraph V where
  Adj i j := ∃ e,owner e=i ∧ owner (f e)=j
  symm := by rintro _ _ ⟨e,rfl,rfl⟩; exact ⟨f e,rfl,congrArg owner (mate.reverse e (mem_univ e))⟩
  loopless := by rintro i ⟨e,h,k⟩; exact simple.noLoop e (h.trans k.symm)

omit [DecidableEq E] in
/-- On the simple event each incident end with an active mate corresponds to exactly
    one active neighbor, giving the graph threshold count used in bootstrap closure. -/
theorem active_neighbors (owner : E → V) (f : E → E) (mate : Mate univ f) (simple : GTAll.Clocks.SimpleEnds owner f)
    (A : Finset V) (i : V) [DecidableRel (matchGraph owner f mate simple).Adj] :
    (((matchGraph owner f mate simple).neighborFinset i) ∩ A).card=
      (univ.filter (fun e => owner e=i ∧ owner (f e)∈A)).card := by
  let s := (univ.filter (fun e => owner e=i ∧ owner (f e)∈A))
  have eq : (matchGraph owner f mate simple).neighborFinset i ∩ A=s.image (fun e => owner (f e)) := by
    ext j
    rw [mem_inter,SimpleGraph.mem_neighborFinset,mem_image]
    constructor
    · rintro ⟨⟨e,h,k⟩,active⟩
      exact ⟨e,mem_filter.mpr ⟨mem_univ _,h,k ▸ active⟩,k⟩
    · rintro ⟨e,he,rfl⟩
      obtain ⟨h,k⟩ := (mem_filter.mp he).2
      exact ⟨⟨e,h,rfl⟩,k⟩
  rw [eq]
  exact card_image_of_injOn (fun x hx y hy h => simple.noParallel
    ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm) h)

end GTAll.ClockQueue
