import GTAll.EnumerationCreatedPairs
import GTAll.EnumerationCanonicalObstructions
namespace GTAll.Enumeration
open Finset GTAll.Pairing
open scoped Classical
variable {E V : Type*} [Fintype E] [LinearOrder E] [LinearOrder V]

omit [Fintype E] [LinearOrder E] [LinearOrder V] in
private theorem unordered_pair_owner_equal {a b x y : E} (owner : E → V) (same : s(a,b)=s(x,y)) :
    owner a=owner b ↔ owner x=owner y := by
  rcases Sym2.eq_iff.mp same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact eq_comm

omit [LinearOrder E] in
private theorem pair_ends_separate (g : Perfect E) {x y u v : E} (xy : g.val x=y) (uv : g.val u=v)
    (different : s(u,v)≠s(x,y)) : u≠x ∧ u≠y ∧ v≠x ∧ v≠y := by
  have vu : g.val v=u := uv ▸ g.property.reverse u (mem_univ _)
  have yx : g.val y=x := xy ▸ g.property.reverse x (mem_univ _)
  refine ⟨?_,?_,?_,?_⟩ <;> intro me <;> apply different <;> apply Sym2.eq_iff.mpr
  · exact Or.inl ⟨me,uv.symm.trans ((congrArg g.val me).trans xy)⟩
  · exact Or.inr ⟨me,uv.symm.trans ((congrArg g.val me).trans yx)⟩
  · exact Or.inr ⟨vu.symm.trans ((congrArg g.val me).trans xy),me⟩
  · exact Or.inl ⟨vu.symm.trans ((congrArg g.val me).trans yx),me⟩

omit [LinearOrder V] in
private theorem fresh_double_after_loop (owner : E → V) (f : Perfect E) {x y a b u v : E}
    (xy : x≠y) (loop : owner x=owner y) (au : a≠u) (sameA : owner a=owner u) (sameB : owner b=owner v)
    (diff : owner a≠owner b) (first : (force x y f).val a=b) (other : (force x y f).val u=v)
    (fresh : f.val a≠b) :
    ∃ i j,f.val i=j ∧ owner i=owner (f.val x) ∧ owner j=owner (f.val y) ∧
      s(i,j)≠s(x,f.val x) ∧ s(i,j)≠s(y,f.val y) := by
  have offAB : s(a,b)≠s(x,y) := fun e => diff ((unordered_pair_owner_equal owner e).mpr loop)
  have offUV : s(u,v)≠s(x,y) := fun e => diff (sameA.trans (((unordered_pair_owner_equal owner e).mpr loop).trans sameB.symm))
  have distinct : s(a,b)≠s(u,v) := by
    intro e
    rcases Sym2.eq_iff.mp e with ⟨ea,_⟩ | ⟨ea,_⟩
    · exact au ea
    · exact diff ((congrArg owner ea).trans sameB.symm)
  have repair := (every_new_pair_after_switch xy f first fresh).resolve_left offAB
  have old : f.val u=v := by by_contra no; exact distinct (repair.trans ((every_new_pair_after_switch xy f other no).resolve_left offUV).symm)
  obtain ⟨ux,uy,vx,vy⟩ := pair_ends_separate (force x y f) (force_sets xy f) other offUV
  have off (a b c d : E) (ac : a≠c) (bc : b≠c) : s(a,b)≠s(c,d) := fun eq =>
    (Sym2.eq_iff.mp eq).elim (fun h => ac h.1) (fun h => bc h.2)
  rcases Sym2.eq_iff.mp repair with ⟨ea,eb⟩ | ⟨ea,eb⟩
  · exact ⟨u,v,old,sameA.symm.trans (congrArg owner ea),sameB.symm.trans (congrArg owner eb),off _ _ _ _ ux vx,off _ _ _ _ uy vy⟩
  · exact ⟨v,u,old ▸ f.property.reverse u (mem_univ _),sameB.symm.trans (congrArg owner eb),sameA.symm.trans (congrArg owner ea),
      off _ _ _ _ vx ux,off _ _ _ _ vy uy⟩

/-- Forcing a new canonical loop can destroy a clean history only by
creating a repair loop or a repair parallel to a preexisting third edge.
There is no charge for the intended loop itself. -/
theorem original_loop_switch_damage (owner : E → V) {x y : E} (forward : x<y) (loop : owner x=owner y)
    (T : Finset (DefectIndex E)) (canonical : T⊆canonicalWitnesses owner) (outside : .inl (x,y)∉T)
    (f : Perfect E) (clean : f∈avoids (defect owner) T) (damage : force x y f∉avoids (defect owner) T) :
    f.val x≠y ∧ (owner (f.val x)=owner (f.val y) ∨
      ∃ i j,f.val i=j ∧ owner i=owner (f.val x) ∧ owner j=owner (f.val y) ∧ s(i,j)≠s(x,f.val x) ∧ s(i,j)≠s(y,f.val y)) := by
  have changed : f.val x≠y := by
    intro h
    have id : force x y f=f := by apply Subtype.ext; funext i; simp [force,relabel,h]
    exact damage (id.symm ▸ clean)
  refine ⟨changed,?_⟩
  obtain ⟨j,hj,hit,z,hz,fresh,changePair⟩ := witness_new_after_switch owner forward.ne f T clean damage
  rcases j with ⟨a,b⟩ | ⟨⟨a,u⟩,⟨b,v⟩⟩
  · obtain rfl := mem_singleton.mp hz
    have own := hit.1.2
    have ab : a<b := (mem_filter.mp (canonical hj)).2.2
    rcases changePair with same | repair
    · rcases Sym2.eq_iff.mp same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (outside hj).elim
      · exact (lt_asymm forward ab).elim
    · exact Or.inl ((unordered_pair_owner_equal owner repair).mp own)
  · obtain ⟨au,bv,cA,cB,diff⟩ := hit.1
    have first := hit.2 (a,b) (by simp [constraints])
    have other := hit.2 (u,v) (by simp [constraints])
    rcases mem_insert.mp hz with rfl | hz
    · exact Or.inr (fresh_double_after_loop owner f forward.ne loop au cA cB diff first other fresh)
    · obtain rfl := mem_singleton.mp hz
      have dis : owner u≠owner v := fun eq => diff (cA.trans (eq.trans cB.symm))
      exact Or.inr (fresh_double_after_loop owner f forward.ne loop au.symm cA.symm cB.symm dis other first fresh)
end GTAll.Enumeration
