import GTAll.MatchingDefects
namespace GTAll.Enumeration
open Finset GTAll.Pairing
variable {E V : Type*} [Fintype E] [DecidableEq E]

/-- If a switch genuinely changes the mating of x, the new repair edge
joins precisely the two previous partners. -/
theorem force_joins_old_partners {x y : E} (f : Perfect E) (xy : x≠y) :
    (force x y f).val (f.val x)=f.val y := by
  have ne : f.val y≠f.val x := by
    intro eq
    have same := congrArg f.val eq
    rw [f.property.reverse _ (mem_univ _),f.property.reverse _ (mem_univ _)] at same
    exact xy same.symm
  have no : f.val y≠y := f.property.moves _ (mem_univ _)
  simp [force,relabel,Equiv.swap_apply_of_ne_of_ne ne no]

/-- All new undirected pairs under one switching are explicitly accounted
for, independently of any graph simplicity or avoidance condition. -/
theorem every_new_pair_after_switch {x y : E} (xy : x≠y) (f : Perfect E) {u v : E}
    (on : (force x y f).val u=v) (newPair : f.val u≠v) :
    s(u,v)=s(x,y) ∨ s(u,v)=s(f.val x,f.val y) := by
  have flip {h : Perfect E} {a b : E} (ab : h.val a=b) : h.val b=a := ab ▸ h.property.reverse _ (mem_univ _)
  have repair := force_joins_old_partners f xy
  have forced := force_sets xy f
  by_cases ux : u=x
  · subst u; exact Or.inl (by rw [←on,forced])
  by_cases uy : u=y
  · subst u; exact Or.inl (by rw [←on,flip forced,Sym2.eq_swap])
  by_cases pu : f.val u=x
  · have eq := flip pu
    rw [←eq] at on ⊢
    exact Or.inr (by rw [←on,repair])
  by_cases qu : f.val u=y
  · have eq := flip qu
    rw [←eq] at on ⊢
    exact Or.inr (by rw [←on,flip repair,Sym2.eq_swap])
  exact (newPair ((force_preserves f rfl ux uy pu qu).symm.trans on)).elim

/-- If a previously avoided witness becomes present, at least one of its
actual constraints is the forced pair or the repair, newly created in this
switch. This holds for any family of earlier defect indices. -/
theorem witness_new_after_switch (owner : E → V) {x y : E} (xy : x≠y) (f : Perfect E)
    (T : Finset (DefectIndex E)) (old : f∈avoids (defect owner) T)
    (damage : force x y f∉avoids (defect owner) T) :
    ∃ i∈T,force x y f∈defect owner i ∧ ∃ z∈constraints i,f.val z.1≠z.2 ∧
      (s(z.1,z.2)=s(x,y) ∨ s(z.1,z.2)=s(f.val x,f.val y)) := by
  classical
  change ¬∀ i∈T,force x y f∉defect owner i at damage
  push_neg at damage
  obtain ⟨i,hi,hit⟩ := damage
  have bad : ¬∀ z∈constraints i,f.val z.1=z.2 := fun all => old i hi ⟨hit.1,all⟩
  push_neg at bad
  obtain ⟨z,hz,ne⟩ := bad
  exact ⟨i,hi,hit,z,hz,ne,every_new_pair_after_switch xy f (hit.2 z hz) ne⟩
end GTAll.Enumeration
