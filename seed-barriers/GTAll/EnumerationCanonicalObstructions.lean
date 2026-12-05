import GTAll.EnumerationExactDisjointForcing
namespace GTAll.Enumeration
open Finset GTAll.Pairing GTAll.Clocks
open scoped Classical
variable {E V : Type*} [Fintype E] [LinearOrder E] [LinearOrder V]

/-- Choose a single orientation for each forbidden loop or double edge. -/
def forwardWitness (owner : E → V) : DefectIndex E → Prop
  | .inl (x,y) => x<y
  | .inr ((x,u),(y,_)) => owner x<owner y ∧ x<u

noncomputable def canonicalWitnesses (owner : E → V) : Finset (DefectIndex E) :=
  univ.filter fun i => admissible owner i ∧ forwardWitness owner i

omit [LinearOrder V] in
private theorem pair_occurs {owner : E → V} {x u y v : E} {f : Perfect E}
    (xu : x≠u) (yv : y≠v) (ox : owner x=owner u) (oy : owner y=owner v)
    (other : owner x≠owner y) (a : f.val x=y) (b : f.val u=v) :
    f∈defect owner (.inr ((x,u),(y,v))) := by
  exact ⟨⟨xu,yv,ox,oy,other⟩,by simp [constraints,a,b]⟩

private theorem orient_one_side {owner : E → V} {x u y v : E} {f : Perfect E}
    (xu : x≠u) (yv : y≠v) (ox : owner x=owner u) (oy : owner y=owner v)
    (other : owner x<owner y) (a : f.val x=y) (b : f.val u=v) :
    ∃ j∈canonicalWitnesses owner,f∈defect owner j := by
  rcases lt_or_gt_of_ne xu with small | big
  · have obs := pair_occurs xu yv ox oy other.ne a b
    exact ⟨.inr ((x,u),(y,v)),mem_filter.mpr ⟨mem_univ _,obs.1,other,small⟩,obs⟩
  · have ord : owner u<owner v := ox ▸ oy ▸ other
    have obs := pair_occurs xu.symm yv.symm ox.symm oy.symm ord.ne b a
    exact ⟨.inr ((u,x),(v,y)),mem_filter.mpr ⟨mem_univ _,obs.1,ord,big⟩,obs⟩

/-- Avoiding the canonical representatives is exactly simplicity of the
original pairing. Both orientations of each underlying matched edge and
both orders of a double edge are accounted for. -/
theorem avoids_canonical_iff_simple (owner : E → V) (f : Perfect E) :
    f∈avoids (defect owner) (canonicalWitnesses owner) ↔ SimpleEnds owner f.val := by
  rw [←defect_free_iff]
  refine ⟨fun avoid i hit => ?_,fun clean j _ => clean j⟩
  suffices h : ∃ j∈canonicalWitnesses owner,f∈defect owner j by
    obtain ⟨j,hj,obs⟩ := h
    exact avoid j hj obs
  have back {x y : E} (e : f.val x=y) : f.val y=x := e ▸ f.property.reverse _ (mem_univ _)
  rcases i with ⟨x,y⟩ | ⟨⟨x,u⟩,⟨y,v⟩⟩
  · obtain ⟨ne,own⟩ := hit.1
    have a := hit.2 (x,y) (by simp [constraints])
    rcases lt_or_gt_of_ne ne with low | high
    · exact ⟨.inl (x,y),mem_filter.mpr ⟨mem_univ _,hit.1,low⟩,hit⟩
    · have obs : f∈defect owner (.inl (y,x)) := ⟨⟨ne.symm,own.symm⟩,by simp [constraints,back a]⟩
      exact ⟨.inl (y,x),mem_filter.mpr ⟨mem_univ _,obs.1,high⟩,obs⟩
  · obtain ⟨xu,yv,ox,oy,other⟩ := hit.1
    have a := hit.2 (x,y) (by simp [constraints])
    have b := hit.2 (u,v) (by simp [constraints])
    rcases lt_or_gt_of_ne other with lo | hi
    · exact orient_one_side xu yv ox oy lo a b
    · exact orient_one_side yv xu oy ox hi (back a) (back b)
end GTAll.Enumeration
