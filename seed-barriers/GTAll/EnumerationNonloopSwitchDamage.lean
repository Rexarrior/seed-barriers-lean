import GTAll.EnumerationCreatedPairs
namespace GTAll.Enumeration
open Finset GTAll.Pairing
open scoped Classical
variable {E V : Type*} [Fintype E] [DecidableEq E]

/-- Four possible physical certificates when forcing a nonloop: a loop on
the repaired ends, a parallel formed by both new edges, or a parallel
formed by either new edge and a surviving old edge. For the forced edge
its certain protected partner is excluded. -/
def nonloopSwitchBad (owner : E → V) (x y : E) (f : Perfect E) (lock : Option (Sym2 E)) : Prop :=
  owner (f.val x)=owner (f.val y) ∨
  s(owner (f.val x),owner (f.val y))=s(owner x,owner y) ∨
  (∃ i j,f.val i=j ∧ (force x y f).val i=j ∧ s(i,j)≠s(x,y) ∧
    s(owner i,owner j)=s(owner (f.val x),owner (f.val y))) ∨
  ∃ i j,f.val i=j ∧ some s(i,j)≠lock ∧ s(owner i,owner j)=s(owner x,owner y)

private theorem classify_new_parallel (owner : E → V) {x y a b u v : E}
    (xy : x≠y) (f : Perfect E) (lock : Option (Sym2 E))
    (different : s(a,b)≠s(u,v)) (same : s(owner a,owner b)=s(owner u,owner v))
    (other : (force x y f).val u=v) (fresh : s(a,b)=s(x,y) ∨ s(a,b)=s(f.val x,f.val y))
    (exclude : s(a,b)=s(x,y) → some s(u,v)≠lock) :
    nonloopSwitchBad owner x y f lock := by
  have owners {i j k l : E} (eq : s(i,j)=s(k,l)) : s(owner i,owner j)=s(owner k,owner l) :=
    congrArg (Sym2.map owner) eq
  rcases fresh with target | repair
  · have obj := same.symm.trans (owners target)
    by_cases old : f.val u=v
    · exact Or.inr (Or.inr (Or.inr ⟨u,v,old,exclude target,obj⟩))
    · rcases every_new_pair_after_switch xy f other old with dup | fix
      · exact (different (target.trans dup.symm)).elim
      · exact Or.inr (Or.inl ((owners fix).symm.trans obj))
  · have obj := same.symm.trans (owners repair)
    by_cases forced : s(u,v)=s(x,y)
    · exact Or.inr (Or.inl (obj.symm.trans (owners forced)))
    · by_cases old : f.val u=v
      · exact Or.inr (Or.inr (Or.inl ⟨u,v,old,other,forced,obj⟩))
      · have again := (every_new_pair_after_switch xy f other old).resolve_left forced
        exact (different (repair.trans again.symm)).elim

/-- Deterministic classification for an arbitrary earlier history. A locked
first edge is permitted provided no earlier witness contains both intended
edges, exactly the property of distinct canonical double witnesses. -/
theorem original_nonloop_switch_damage (owner : E → V) {x y : E} (xy : x≠y) (cross : owner x≠owner y)
    (f : Perfect E) (T : Finset (DefectIndex E)) (lock : Option (Sym2 E))
    (exclude : ∀ i∈T,∀ z∈constraints i,s(z.1,z.2)=s(x,y) →
      ∀ w∈constraints i,some s(w.1,w.2)≠lock)
    (clean : f∈avoids (defect owner) T) (damage : force x y f∉avoids (defect owner) T) :
    f.val x≠y ∧ nonloopSwitchBad owner x y f lock := by
  refine ⟨?_,?_⟩
  · intro hit
    have id : force x y f=f := by apply Subtype.ext; funext a; simp [force,relabel,hit]
    exact damage (id.symm ▸ clean)
  obtain ⟨i,hi,present,z,hz,_,fresh⟩ := witness_new_after_switch owner xy f T clean damage
  rcases i with ⟨a,b⟩ | ⟨⟨a,u⟩,⟨b,v⟩⟩
  · obtain rfl := mem_singleton.mp hz
    have lo := present.1.2
    rcases fresh with target | repair
    · rcases Sym2.eq_iff.mp target with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (cross lo).elim
      · exact (cross lo.symm).elim
    · rcases Sym2.eq_iff.mp repair with ⟨aa,bb⟩ | ⟨aa,bb⟩
      · exact Or.inl ((congrArg owner aa).symm.trans (lo.trans (congrArg owner bb)))
      · exact Or.inl ((congrArg owner bb).symm.trans (lo.symm.trans (congrArg owner aa)))
  · obtain ⟨au,_,cA,cB,distinct⟩ := present.1
    let i : DefectIndex E := .inr ((a,u),(b,v))
    have first : (a,b)∈constraints i := by simp [i,constraints]
    have second : (u,v)∈constraints i := by simp [i,constraints]
    have dis : s(a,b)≠s(u,v) := fun eq => (Sym2.eq_iff.mp eq).elim (fun h => au h.1)
      (fun h => distinct ((congrArg owner h.1).trans cB.symm))
    have sides : s(owner a,owner b)=s(owner u,owner v) := by rw [cA,cB]
    rcases mem_insert.mp hz with rfl | secondZ
    · exact classify_new_parallel owner xy f lock dis sides (present.2 _ second) fresh
        (fun h => exclude i hi _ first h _ second)
    · obtain rfl := mem_singleton.mp secondZ
      exact classify_new_parallel owner xy f lock dis.symm sides.symm (present.2 _ first) fresh
        (fun h => exclude i hi _ second h _ first)
end GTAll.Enumeration
