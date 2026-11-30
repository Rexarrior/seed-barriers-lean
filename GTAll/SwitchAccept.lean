import GTAll.SwitchNeighbourhood

namespace GTAll.Enumeration
open Finset GTAll.Clocks
open scoped Classical
set_option autoImplicit false
variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

theorem outside_accepts (owner : E → V) (f : Perfect E) (x y : E) (old : SimpleEnds owner f.val)
    (safe : y∉risky owner f x) : SimpleEnds owner (force x y f).val := by
  let a := f.val x
  let z := f.val y
  let g := force x y f
  have rev (e) := f.property.reverse e (mem_univ _)
  have yout : y∉nearEnds owner f (owner x) := fun h => safe (mem_union_left _ h)
  have zout : z∉nearEnds owner f (owner a) := fun h => safe (mem_union_right _ (mem_image.mpr ⟨z,h,rev y⟩))
  have A := (not_or.mp (fun h => yout ((near_iff _ _ _ _).mpr h)))
  have B := (not_or.mp (fun h => zout ((near_iff _ _ _ _).mpr h)))
  have ay : owner a≠owner y := fun h => A.2 ⟨x,rfl,h⟩
  have xz : owner x≠owner z := fun h => B.2 ⟨a,rfl,(congrArg owner (rev x)).trans h⟩
  have d01 : owner x≠owner a := old.noLoop x
  have d02 : owner x≠owner y := Ne.symm A.1
  have d03 : owner x≠owner z := xz
  have d12 : owner a≠owner y := ay
  have d13 : owner a≠owner z := Ne.symm B.1
  have d23 : owner y≠owner z := old.noLoop y
  have distinct : Function.Injective (![owner x,owner a,owner y,owner z] : Fin 4 → V) := by
    intro i j eq; fin_cases i <;> fin_cases j <;> simp_all
  have xy : x≠y := fun eq => d02 (congrArg owner eq)
  have za : z≠a := fun eq => d13 (congrArg owner eq.symm)
  have zy : z≠y := fun eq => d23 (congrArg owner eq.symm)
  have az : g.val a=z := by
    change Equiv.swap a y (f.val ((Equiv.swap a y).symm a))=z
    simp [Equiv.swap_apply_of_ne_of_ne za zy,z]
  apply cross_simple owner f g x a y z old distinct A.2 B.2 (force_sets xy f) az
  intro e ex ea ey ez
  apply force_preserves f rfl ex ey
  · intro h; exact ea ((rev e).symm.trans (congrArg f.val h))
  · intro h; exact ez ((rev e).symm.trans (congrArg f.val h))

/-- Uniform upper bound on the number of rejected proposals, after an arbitrary
    already revealed matching prefix. The allowed completions enforce both
    global simplicity and every previously exposed pair, including orientation. -/
theorem rejected_proposals (owner : E → V) (T : Finset (E × E)) (x : E) (D : ℕ)
    (cap : ∀ w,(ownerRow owner w).card≤D) (f : Perfect E) (ok : SimpleEnds owner f.val)
    (observed : ∀ p∈T,f.val p.1=p.2) (fresh : ∀ p∈T,p.1≠x ∧ p.2≠x) :
    ((univ.filter (fun y => y≠x ∧ ∀ p∈T,p.1≠y ∧ p.2≠y)).filter (fun y =>
      ¬(SimpleEnds owner (force x y f).val ∧ ∀ p∈T,(force x y f).val p.1=p.2))).card≤2*((D+1)*D) := by
  classical
  refine (card_le_card ?_).trans (risky_count owner f x D cap)
  intro y hy
  obtain ⟨h,rej⟩ := mem_filter.mp hy
  obtain ⟨_,free⟩ := (mem_filter.mp h).2
  by_contra safe
  apply rej
  refine ⟨outside_accepts owner f x y ok safe,?_⟩
  intro p hp
  exact force_preserves f (observed p hp) (fresh p hp).1 (free p hp).1 (fresh p hp).2 (free p hp).2

end GTAll.Enumeration
