import GTAll.EnumerationNonloopSwitchDamage
import GTAll.EnumerationRepairParallelPrice
import GTAll.EnumerationOldParallelPrice
namespace GTAll.Enumeration
open Finset GTAll.Pairing MeasureTheory
open scoped Classical
variable {E V : Type*} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
private theorem orient_old_pair (owner : E → V) (f : Perfect E) {i j a b : E}
    (old : f.val i=j) (owners : s(owner i,owner j)=s(owner a,owner b)) :
    ∃ u v,f.val u=v ∧ owner u=owner a ∧ owner v=owner b ∧ s(u,v)=s(i,j) := by
  rcases Sym2.eq_iff.mp owners with h | h
  · exact ⟨i,j,old,h.1,h.2,rfl⟩
  · exact ⟨j,i,old ▸ f.property.reverse i (mem_univ _),h.2,h.1,Sym2.eq_swap⟩

private theorem changed_edge_absent {x y i j : E} (f : Perfect E) (xy : x≠y) (fresh : f.val x≠y)
    (survives : (force x y f).val i=j) : s(i,j)≠s(x,f.val x) ∧ s(i,j)≠s(y,f.val y) := by
  let g := force x y f
  have direct : g.val x=y := force_sets xy f
  have back : g.val y=x := direct ▸ g.property.reverse x (mem_univ _)
  have other : f.val y≠x := fun eq => fresh (eq ▸ f.property.reverse y (mem_univ _))
  have flip : g.val j=i := survives ▸ g.property.reverse i (mem_univ _)
  constructor
  · intro eq
    rcases Sym2.eq_iff.mp eq with ⟨a,b⟩ | ⟨a,b⟩
    · exact fresh (b.symm.trans (survives.symm.trans ((congrArg g.val a).trans direct)))
    · exact fresh (a.symm.trans (flip.symm.trans ((congrArg g.val b).trans direct)))
  · intro eq
    rcases Sym2.eq_iff.mp eq with ⟨a,b⟩ | ⟨a,b⟩
    · exact other (b.symm.trans (survives.symm.trans ((congrArg g.val a).trans back)))
    · exact other (a.symm.trans (flip.symm.trans ((congrArg g.val b).trans back)))

/-- Convert every kind of nonloop switch damage to an original-bit event
for which short-cylinder probabilities apply. This also retains the
explicit exclusion of the already prescribed partner in the last event. -/
theorem original_nonloop_damage_price_events (owner : E → V) {x y : E} (xy : x≠y)
    (f : Perfect E) (lock : Option (Sym2 E)) (fresh : f.val x≠y) (bad : nonloopSwitchBad owner x y f lock) :
    (f.val x≠y ∧ owner (f.val x)=owner (f.val y)) ∨
    f.val x∈ports owner x ∪ ports owner y ∨
    (f.val x≠y ∧ ∃ i j,f.val i=j ∧ owner i=owner (f.val x) ∧ owner j=owner (f.val y) ∧
      s(i,j)≠s(x,f.val x) ∧ s(i,j)≠s(y,f.val y)) ∨
    ∃ i j,f.val i=j ∧ owner i=owner x ∧ owner j=owner y ∧ some s(i,j)≠lock := by
  rcases bad with loop | both | ⟨i,j,e,h,_,same⟩ | ⟨i,j,e,except,same⟩
  · exact Or.inl ⟨fresh,loop⟩
  · apply Or.inr; apply Or.inl
    rcases Sym2.eq_iff.mp both with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h.1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h.1⟩)
  · obtain ⟨u,v,m,ou,ov,s⟩ := orient_old_pair owner f e same
    obtain ⟨left,right⟩ := changed_edge_absent f xy fresh h
    exact Or.inr (Or.inr (Or.inl ⟨fresh,u,v,m,ou,ov,(fun eq => left (s.symm.trans eq)),(fun eq => right (s.symm.trans eq))⟩))
  · obtain ⟨u,v,m,ou,ov,s⟩ := orient_old_pair owner f e same
    exact Or.inr (Or.inr (Or.inr ⟨u,v,m,ou,ov,by rw [s]; exact except⟩))
end GTAll.Enumeration
