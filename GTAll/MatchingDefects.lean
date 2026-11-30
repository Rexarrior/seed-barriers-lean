import GTAll.ForcedMass

namespace GTAll.Enumeration
open Finset GTAll.Pairing GTAll.Clocks
set_option autoImplicit false
open scoped Classical

abbrev DefectIndex (E : Type*) := (E × E) ⊕ ((E × E) × (E × E))

variable {E V : Type*} [Fintype E] [DecidableEq E]

/-- In a double descriptor each ordered pair consists of two ports at the
    same vertex. Crosswise partners make two edges between the vertices. -/
def admissible (owner : E → V) : DefectIndex E → Prop
  | .inl (x,y) => x≠y ∧ owner x=owner y
  | .inr ((x,u),(y,v)) => x≠u ∧ y≠v ∧ owner x=owner u ∧ owner y=owner v ∧ owner x≠owner y

def constraints : DefectIndex E → Finset (E × E)
  | .inl (x,y) => {(x,y)}
  | .inr ((x,u),(y,v)) => {(x,y),(u,v)}

def ends : DefectIndex E → Finset E
  | .inl (x,y) => {x,y}
  | .inr ((x,u),(y,v)) => {x,u,y,v}

def defect (owner : E → V) (i : DefectIndex E) : Set (Perfect E) :=
  {f | admissible owner i ∧ ∀ uv∈constraints i,f.val uv.1=uv.2}

theorem defect_free_iff (owner : E → V) (f : Perfect E) :
    (∀ i,f∉defect owner i) ↔ SimpleEnds owner f.val := by
  constructor
  · intro none
    have noLoop (x : E) : owner x≠owner (f.val x) := by
      intro eq
      exact none (.inl (x,f.val x)) ⟨⟨(f.property.moves _ (mem_univ _)).symm,eq⟩,by simp [constraints]⟩
    refine ⟨noLoop,?_⟩
    intro x u own target
    by_contra xu
    have partners : f.val x≠f.val u := fun h => xu (by
      have t := congrArg f.val h
      simpa [f.property.reverse _ (mem_univ _)] using t)
    exact none (.inr ((x,u),(f.val x,f.val u))) ⟨⟨xu,partners,own,target,noLoop x⟩,by simp [constraints]⟩
  · intro simple i occurred
    rcases i with ⟨x,y⟩|⟨⟨x,u⟩,⟨y,v⟩⟩
    · have edge := occurred.2 (x,y) (by simp [constraints])
      exact simple.noLoop x (by rw [edge]; exact occurred.1.2)
    · obtain ⟨xu,_,own,target,_⟩ := occurred.1
      have xy := occurred.2 (x,y) (by simp [constraints])
      have uv := occurred.2 (u,v) (by simp [constraints])
      exact xu (simple.noParallel own (by rw [xy,uv]; exact target))

omit [Fintype E] in
theorem ends_of_constraint {i : DefectIndex E} {w : E × E} (hw : w∈constraints i) :
    w.1∈ends i ∧ w.2∈ends i := by
  rcases i with ⟨x,y⟩|⟨⟨x,u⟩,⟨y,v⟩⟩
  · simp [constraints] at hw; subst w; simp [ends]
  · simp [constraints] at hw; rcases hw with rfl|rfl <;> simp [ends]

theorem force_keeps_disjoint {owner : E → V} {x y : E} (f : Perfect E) (T : Finset (DefectIndex E))
    (free : ∀ j∈T,admissible owner j → x∉ends j ∧ y∉ends j) (good : force x y f∈avoids (defect owner) T) :
    f∈avoids (defect owner) T := by
  intro j hj h
  apply good j hj
  refine ⟨h.1,?_⟩
  intro w hw
  obtain ⟨a,b⟩ := ends_of_constraint hw
  obtain ⟨ax,ay⟩ := free j hj h.1
  exact force_preserves f (h.2 w hw) (fun e => ax (e ▸ a)) (fun e => ay (e ▸ a))
    (fun e => ax (e ▸ b)) (fun e => ay (e ▸ b))

end GTAll.Enumeration
