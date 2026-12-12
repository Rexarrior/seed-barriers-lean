import Hypercube.MarkedCoordinates
import Mathlib.Logic.Equiv.Fin.Basic

namespace Hypercube.MarkedFamily
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Extension

noncomputable def wordEquiv (d : Nat) : Fin (2^d) ≃ Cube d :=
  Equiv.ofBijective (fun x => Hypercube.bits d x.val)
    ⟨fun _ _ h => Fin.ext (bits_inj (by omega) (by omega) h), bits_surj d⟩

@[simp] theorem word_apply (d) (x : Fin (2^d)) : wordEquiv d x = Hypercube.bits d x.val := rfl
@[simp] theorem word_zero (d) : wordEquiv d 0 = zeroCube := by
  funext i
  simp [Hypercube.bits,zeroCube]

theorem word_edge {d} {x y : Fin (2^d)} (h : Extension.bits d x y) :
    adj d (wordEquiv d x) (wordEquiv d y) := by
  obtain ⟨i,hi⟩ := h
  simp only [word_apply,hi]
  exact bits_flip_adj _ _ _ i.isLt

private instance decDiff {d} (a b : Cube d) : Decidable (DiffOne a b) :=
  inferInstanceAs (Decidable (∃ i : Fin d, a i ≠ b i ∧ ∀ j, j ≠ i → a j = b j))

theorem outer_edge {x y : Z} (h : adj 3 (wordEquiv 3 x) (wordEquiv 3 y)) : gz x y := by
  have hh : ∀ a b : Z, DiffOne (Hypercube.bits 3 a.val) (Hypercube.bits 3 b.val) → gz a b := by decide
  exact hh x y (diffOne_of_adj h)

theorem outer_special {x : Z} (h : wordEquiv 3 x = zeroCube ∨ adj 3 zeroCube (wordEquiv 3 x)) :
    x ∈ ([0,1,2,4] : List Z) := by
  rcases h with h|h
  · have he := (wordEquiv 3).injective (h.trans (word_zero 3).symm)
    simp [he]
  · have HE := outer_edge (x := 0) (y := x) (by rw [word_zero]; exact h)
    exact (by decide : ∀ i : Z, gz 0 i → i ∈ ([0,1,2,4] : List Z)) _ HE

noncomputable def pairCoords (m : Nat) : Fin (2*m) ≃ Fin m × Bool :=
  Fintype.equivOfCardEq (by simp [Nat.mul_comm])

noncomputable def innerEquiv (m : Nat) : Inner m ≃ Cube (2*m) where
  toFun s j := decide (pairCoords m j ∈ s)
  invFun x := Finset.univ.filter (fun c => x ((pairCoords m).symm c))
  left_inv s := by ext c; simp
  right_inv x := by funext j; simp

@[simp] theorem inner_apply (m) (s : Inner m) (j : Fin (2*m)) :
    innerEquiv m s j = decide (pairCoords m j ∈ s) := rfl

theorem inner_edge {m} {s t : Inner m} : flipRel s t ↔ adj (2*m) (innerEquiv m s) (innerEquiv m t) := by
  let e := pairCoords m
  have erase_edge (a : Inner m) (c) (hc : c ∈ a) :
      adj (2*m) (innerEquiv m a) (innerEquiv m (a.erase c)) := by
    apply adj_of_diffOne
    refine ⟨e.symm c, ?_, ?_⟩
    · simp [inner_apply, e, hc]
    · intro j hj
      have hne : pairCoords m j ≠ c := fun eq => hj (e.injective (eq.trans (e.apply_symm_apply _).symm))
      simp [inner_apply,hne]
  constructor
  · rintro (⟨c,hc,rfl⟩|⟨c,hc,rfl⟩)
    · exact erase_edge _ _ hc
    · exact (erase_edge _ _ hc).symm
  · intro h
    obtain ⟨j,hj,ho⟩ := diffOne_of_adj h
    have same (c) (hc : c ≠ e j) : c ∈ s ↔ c ∈ t := by
      have hne : e.symm c ≠ j := fun eq => hc ((e.apply_symm_apply c).symm.trans (congrArg e eq))
      simpa [e] using ho (e.symm c) hne
    by_cases hs : e j ∈ s
    · have ht : e j ∉ t := by intro ht; exact hj (by simp only [inner_apply,show pairCoords m j ∈ s from hs,show pairCoords m j ∈ t from ht])
      left
      refine ⟨e j,hs,?_⟩
      ext c
      by_cases he : c = e j
      · subst c; simp [ht]
      · simp [he,same c he]
    · have ht : e j ∈ t := by by_contra hn; exact hj (by simp [inner_apply,show pairCoords m j ∉ s from hs,show pairCoords m j ∉ t from hn])
      right
      refine ⟨e j,ht,?_⟩
      ext c
      by_cases he : c = e j
      · subst c; simp [hs]
      · simp [he,same c he]

variable {k t : Nat}

theorem appendAcross {a b : Cube k} (x : Cube t) (h : (hypercube k).Adj a b) :
    (hypercube (k+t)).Adj (Fin.append a x) (Fin.append b x) := by
  obtain ⟨i,hi,hr⟩ := diffOne_of_adj h
  apply adj_of_diffOne
  refine ⟨Fin.castAdd t i, by simpa using hi, ?_⟩
  intro j
  refine Fin.addCases (fun q hq => ?_) (fun q _ => ?_) j
  · simp only [Fin.append_left]
    exact hr q (fun e => hq (congrArg (Fin.castAdd t) e))
  · simp

theorem appendWithin (a : Cube k) {x y : Cube t} (h : (hypercube t).Adj x y) :
    (hypercube (k+t)).Adj (Fin.append a x) (Fin.append a y) := by
  obtain ⟨i,hi,hr⟩ := diffOne_of_adj h
  apply adj_of_diffOne
  refine ⟨Fin.natAdd k i, by simpa using hi, ?_⟩
  intro j
  refine Fin.addCases (fun q _ => ?_) (fun q hq => ?_) j
  · simp
  · simp only [Fin.append_right]
    exact hr q (fun e => hq (congrArg (Fin.natAdd k) e))


end Hypercube.MarkedFamily
