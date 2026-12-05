import GTAll.EnumerationDoubleEdgeMoment

namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Clocks GTAll.GraphPorts
open scoped Classical

private theorem all_terms_zero {A : Type*} [Fintype A] (g : A → ℝ) (hn : ∀ x,0≤g x) :
    (∑ x,g x)=0 ↔ ∀ x,g x=0 := by
  simpa only [Finset.mem_univ,true_implies] using
    (Finset.sum_eq_zero_iff_of_nonneg (s:=univ) (fun x _ => hn x))

private theorem no_witness {I : Type*} [Fintype I] {J : I → Type*} [∀ i,Fintype (J i)]
    {K : ∀ i,J i → Type*} [∀ i j,Fintype (K i j)]
    (P : ∀ i j,K i j → Prop) [∀ i j k,Decidable (P i j k)] :
    (∑ i,∑ j,∑ k,if P i j k then (1:ℝ) else 0)=0 ↔ ∀ i j k,¬P i j k := by
  have cell (i j k) : 0≤(if P i j k then (1:ℝ) else 0) := by split <;> norm_num
  have row (i j) := Finset.sum_nonneg (s:=univ) (fun k _ => cell i j k)
  let g i j k : ℝ := if P i j k then 1 else 0
  have outer := all_terms_zero (fun i => ∑ j,∑ k,g i j k) (fun i => sum_nonneg fun j _ => row i j)
  rw [outer]
  simp_rw [all_terms_zero (fun j => ∑ k,g _ j k) (row _),all_terms_zero (g _ _) (cell _ _)]
  dsimp only [g]
  constructor
  · intro hn i j k h
    simpa only [if_pos h,one_ne_zero] using hn i j k
  · intro hn i j k
    rw [if_neg (hn i j k)]

/-- Zero loops and zero pairs of parallel edges characterize simplicity of the actual
mate permutation, for every endpoint assignment, including isolated vertices. -/
theorem simple_iff_zero_defects {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (owner : E → V) (f : Perfect E) :
    SimpleEnds owner f.val ↔ loopCount owner f=0 ∧ parallelPairCount owner f=0 := by
  classical
  let L (v : V) (x y : Port owner v) := f.val x.val=y.val
  let D (z : OrderedDistinct V) (p : OrderedDistinct (Port owner z.1)) (q : OrderedDistinct (Port owner z.2.val)) :=
    f.val p.1.val=q.1.val ∧ f.val p.2.val.val=q.2.val.val
  have loops : loopCount owner f=0 ↔ ∀ v x y,¬L v x y := by
    rw [loopCount,div_eq_zero_iff]; norm_num only; simp only [or_false]
    exact no_witness L
  have double : parallelPairCount owner f=0 ↔ ∀ z p q,¬D z p q := by
    rw [parallelPairCount,div_eq_zero_iff]; norm_num only; simp only [or_false]
    exact no_witness D
  rw [loops,double]
  constructor
  · intro s
    constructor
    · intro v x y eq
      exact s.noLoop x.val (x.property.trans (y.property.symm.trans (congrArg owner eq.symm)))
    · intro z p q h
      have dest := (congrArg owner h.1).trans ((q.1.property.trans q.2.val.property.symm).trans (congrArg owner h.2.symm))
      have eq := s.noParallel (p.1.property.trans p.2.val.property.symm) dest
      exact p.2.property (Subtype.ext eq.symm)
  · rintro ⟨hl,hd⟩
    have nl (x : E) : owner x≠owner (f.val x) := by
      intro h
      exact hl (owner x) ⟨x,rfl⟩ ⟨f.val x,h.symm⟩ rfl
    refine ⟨nl,?_⟩
    intro x y same dest
    apply Classical.byContradiction
    intro xy
    let z : OrderedDistinct V := ⟨owner x,owner (f.val x),(nl x).symm⟩
    let p : OrderedDistinct (Port owner z.1) := ⟨⟨x,rfl⟩,⟨y,same.symm⟩,fun h => xy (congrArg Subtype.val h.symm)⟩
    have inj : Function.Injective f.val := (show Function.LeftInverse f.val f.val from fun e => f.property.reverse e (mem_univ e)).injective
    let q : OrderedDistinct (Port owner z.2.val) := ⟨⟨f.val x,rfl⟩,⟨f.val y,dest.symm⟩,fun h => xy (inj (congrArg Subtype.val h.symm))⟩
    exact hd z p q ⟨rfl,rfl⟩

end GTAll.Enumeration
