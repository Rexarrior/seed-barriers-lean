import Hypercube.ExtensionMarked
/-! The two-star extension of the earlier hypercube package, with an arbitrary
three-neighbour set on each leaf. Its graph and closure operators come from Extension. -/
namespace Hypercube.PrescribedFace.Eight
open Extension
def paid {X : Type*} (o : X) (L : Z × X → Prop) (old : Z × X → Prop)
    (patch : Z × Y → Prop) (v : Y × (Z × X)) : Prop :=
  (v.1 = 0 ∧ old v.2) ∨ (v.1 ∈ leaves ∧ L v.2) ∨
    (patch (v.2.1,v.1) ∧ v.2.2 = o)

private theorem full_stars {X : Type*} {g : Rel X} {o : X} {L : Z × X → Prop}
    {old : Z × X → Prop} {patch : Z × Y → Prop}
    (inner : Fills 3 (Box gz g) (fun v => v.1 = 0 ∨ L v))
    (base : Fills 4 (Box gz g) (fun v => v.1 = 0 ∨ old v))
    (P : Y × (Z × X) → Prop) (hc : Closed 4 (Box gy (Box gz g)) P)
    (hs : ∀ v, v.2.1 = 0 ∨ paid o L old patch v → P v) :
    ∀ y ∈ stars, ∀ v, P (y,v) := by
  have zero : ∀ v, P (0,v) := by
    apply base _ (lower hc 0 [] (by simp) (by decide) (by simp))
    intro v hv
    exact hs _ (hv.imp_right (fun h => Or.inl ⟨rfl,h⟩))
  have fromLeaf (y : Y) (hy : y ∈ leaves) (v : Z × X) (hv : L v) : P (y,v) :=
    hs _ (Or.inr (Or.inr (Or.inl ⟨hy,hv⟩)))
  have flood (y i : Y) (hi : i ≠ y ∧ gy y i) (full : ∀ v, P (i,v))
      (ready : ∀ v, L v → P (y,v)) : ∀ v, P (y,v) := by
    refine inner _ (lower hc y [i] (by simp) (by simp) ?_) ?_
    · simpa using And.intro hi.1 (And.intro hi.2 full)
    · intro v hv
      exact hv.elim (fun h => hs _ (Or.inl h)) (ready v)
  have center (y : Y) (s : List Y) (hy : (0 : Y) ≠ y ∧ gy y 0)
      (hd : s.Nodup) (hn : 4 ≤ s.length)
      (hadj : ∀ i ∈ s, i ≠ y ∧ gy y i ∧ (i = 0 ∨ i ∈ leaves)) : ∀ v, P (y,v) := by
    apply flood y 0 hy zero
    intro v hv
    apply pool hc y v s [] hd (by simp) (by simpa using hn) ?_ (by simp)
    intro i hi
    obtain ⟨ne,ad,hl⟩ := hadj i hi
    refine ⟨ne,ad,?_⟩
    rcases hl with rfl|hl
    · exact zero v
    · exact fromLeaf _ hl _ hv
  have c1 := center 1 [0,3,5,9] (by decide) (by decide) (by decide) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro i (rfl|rfl|rfl|rfl) <;> decide)
  have c2 := center 16 [0,48,80,144] (by decide) (by decide) (by decide) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro i (rfl|rfl|rfl|rfl) <;> decide)
  have layout : ∀ y ∈ stars, y = 0 ∨ y = 1 ∨ y = 16 ∨
      (y ∈ leaves ∧ (1 ≠ y ∧ gy y 1 ∨ 16 ≠ y ∧ gy y 16)) := by
    simp only [stars,List.mem_cons,List.mem_nil_iff,or_false]
    rintro y (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide
  intro y hy
  rcases layout y hy with rfl|rfl|rfl|⟨hl,ha|ha⟩
  · exact zero
  · exact c1
  · exact c2
  · exact flood _ _ ha c1 (fromLeaf _ hl)
  · exact flood _ _ ha c2 (fromLeaf _ hl)


private def reorder {X : Type*} : X × (Z × Y) → Y × (Z × X) :=
  fun p => (p.2.2,p.2.1,p.1)

private theorem plane_closed {X : Type*} {g : Rel X} {P : Y × (Z × X) → Prop}
    (hc : Closed 4 (Box gy (Box gz g)) P) :
    Closed 4 (Box g (Box gz gy)) (fun v => P (reorder v)) := by
  apply closed_map hc reorder
  · rintro ⟨x,z,y⟩ ⟨x',z',y'⟩ h
    simpa [reorder, and_comm, and_left_comm, and_assoc] using h
  · rintro ⟨x,z,y⟩ ⟨x',z',y'⟩ (⟨hx,hp⟩ | ⟨rfl,⟨hz,he⟩|⟨he,hy⟩⟩)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
      exact Or.inr ⟨rfl, Or.inr ⟨rfl,hx⟩⟩
    · exact Or.inr ⟨he, Or.inl ⟨hz,rfl⟩⟩
    · exact Or.inl ⟨hy,Prod.ext he rfl⟩

/-- The extension from an arbitrary marked base, stated on Cartesian factors.
The finite patch certificate is supplied in the eleven-dimensional plane. -/
theorem extension {X : Type*} {g : Rel X} {o : X} {L : Z × X → Prop}
    {old : Z × X → Prop} {patch : Z × Y → Prop}
    (one : Fills 1 g (· = o)) (loopless : ∀ x, ¬g x x) (inner : Fills 3 (Box gz g) (fun v => v.1 = 0 ∨ L v))
    (base : Fills 4 (Box gz g) (fun v => v.1 = 0 ∨ old v))
    (patchOK : Fills 4 (Box gz gy) (fun v => v.1 = 0 ∨ v.2 ∈ stars ∨ patch v)) :
    Fills 4 (Box gy (Box gz g)) (fun v => v.2.1 = 0 ∨ paid o L old patch v) := by
  intro P hc hs
  have star := full_stars inner base P hc hs
  have hp := plane_closed hc
  let Q : X → Prop := fun x => ∀ v : Z × Y, P (v.2,v.1,x)
  have free (x : X) (v : Z × Y) (hv : v.1 = 0 ∨ v.2 ∈ stars) : P (v.2,v.1,x) :=
    hv.elim (fun h => hs _ (Or.inl h)) (fun h => star _ h _)
  have start : Q o := by
    apply patchOK _ (lower hp o [] (by simp) (by simp) (by simp))
    intro v hv
    rcases hv with hz|hy|h
    · exact free o v (Or.inl hz)
    · exact free o v (Or.inr hy)
    · exact hs _ (Or.inr (Or.inr (Or.inr ⟨h,rfl⟩)))
  have walk : Closed 1 g Q := by
    intro x s _ hn hall
    cases s with
    | nil => simp at hn
    | cons i t =>
      obtain ⟨h,full⟩ := hall i (by simp)
      have ne : i ≠ x := fun he => loopless x (he ▸ h)
      apply plane_three _ (lower hp x [i] (by simp) (by simp) ?_) (free x)
      simpa [Q,reorder] using And.intro ne (And.intro h full)
  have all := one Q walk (fun _ he => he ▸ start)
  rintro ⟨y,z,x⟩
  exact all x (z,y)

end Hypercube.PrescribedFace.Eight
