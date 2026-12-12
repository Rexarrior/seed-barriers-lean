import Hypercube.Alignment
import Hypercube.SyncTime

/-! Match the four low marked axes to the four helper axes while aligning
the exterior centre with the centre of the punctured face. -/
namespace Hypercube.OddSections

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Alignment (Cube zero)

theorem dist_change {d : ℕ} (p : Equiv.Perm (Fin d)) (b x y : Cube d) :
    Time.dist (Alignment.change p b x) (Alignment.change p b y) = Time.dist x y := by
  unfold Time.dist
  rw [← Finset.card_map p.toEmbedding]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨j,hj,rfl⟩
    change xor (x (p j)) (b j) ≠ xor (y (p j)) (b j) at hj
    cases b j <;> simpa using hj
  · intro hi
    refine ⟨p.symm i,?_,p.apply_symm_apply i⟩
    change xor (x (p (p.symm i))) (b (p.symm i)) ≠ xor (y (p (p.symm i))) (b (p.symm i))
    rw [p.apply_symm_apply]
    cases b (p.symm i) <;> simpa using hi

/-- An isometric correspondence between the exterior and face coordinates. -/
structure Chart (k t : ℕ) (center : Cube k) (b : Cube (k+t))
    (helper : Cube k → Prop) (marks : Fin 4 → Cube (k+t)) where
  equiv : Cube (k+t) ≃ Cube (k+t)
  adj : ∀ {x y}, (hypercube _).Adj x y → (hypercube _).Adj (equiv x) (equiv y)
  back : ∀ {x y}, (hypercube _).Adj x y → (hypercube _).Adj (equiv.symm x) (equiv.symm y)
  isometric : ∀ x y, Time.dist (equiv x) (equiv y) = Time.dist x y
  center_eq : equiv b = Fin.append center (zero t)
  hits : ∀ a, helper a → ∃ j s, equiv (marks j) = Fin.append a s

/-- Use a permutation of the four distinguished axes to match the low four
bits of the exterior centre to the deleted address's displacement. -/
theorem aligned_chart {k t : ℕ} (h4 : 4 ≤ k) (h12 : k ≤ 12)
    (hn : k = 4 ∨ 12 ≤ k+t) (root center : Cube k) (b : Cube (k+t))
    (helper : Cube k → Prop) (marks : Fin 4 → Cube (k+t))
    (low : ∀ j (i : Fin (k+t)), i.val < 4 → marks j i = decide (j.val = i.val))
    (zeros : ∀ j (i : Fin (k+t)), 12 ≤ k+t → k+t-8 ≤ i.val → marks j i = false)
    (centerZero : ∀ i : Fin (k+t), 12 ≤ k+t → k+t-8 ≤ i.val → b i = false)
    (axis : Fin k → Fin k) (axisInj : Function.Injective axis)
    (perm : Equiv.Perm (Fin 4))
    (shape : ∀ a, helper a → ∃ j : Fin 4, ∀ i,
      xor (a i) (root i) = decide (j.val = (axis i).val))
    (centerShape : ∀ i : Fin k, xor (center i) (root i) =
      if h : (axis i).val < 4 then b ⟨(perm ⟨(axis i).val,h⟩).val,by have := (perm ⟨(axis i).val,h⟩).isLt; omega⟩
      else false) :
    Nonempty (Chart k t center b helper marks) := by
  let sel (i : Fin k) : Fin (k+t) :=
    if h : (axis i).val < 4 then
      ⟨(perm ⟨(axis i).val,h⟩).val,by have := (perm ⟨(axis i).val,h⟩).isLt; omega⟩
    else
      ⟨t + (axis i).val,by have := (axis i).isLt; omega⟩
  have inj : Function.Injective sel := by
    intro i j h
    apply axisInj
    apply Fin.ext
    have hv := congrArg Fin.val h
    by_cases hi : (axis i).val < 4 <;> by_cases hj : (axis j).val < 4
    · simp [sel,hi,hj] at hv
      exact congrArg (fun x : Fin 4 => x.val) (perm.injective (Fin.ext hv))
    · have hp := (perm ⟨(axis i).val,hi⟩).isLt
      simp [sel,hi,hj] at hv
      omega
    · have hp := (perm ⟨(axis j).val,hj⟩).isLt
      simp [sel,hi,hj] at hv
      omega
    · simpa [sel,hi,hj] using hv
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (Fin.castAdd t : Fin k → Fin (k+t)) sel
    (by intro i j e; exact Fin.ext (by simpa using congrArg Fin.val e)) inj
  let off (i : Fin (k+t)) := xor (b (p i)) (Fin.append center (zero t) i)
  let e := Alignment.change p off
  have centerEq : e b = Fin.append center (zero t) := by
    funext i
    change xor (b (p i)) (xor (b (p i)) (Fin.append center (zero t) i)) = _
    cases b (p i) <;> cases Fin.append center (zero t) i <;> decide
  refine ⟨⟨e,Alignment.change_adj _ _,Alignment.change_back_adj _ _,dist_change _ _,centerEq,?_⟩⟩
  intro a ha
  obtain ⟨j,hj⟩ := shape a ha
  let j' := perm j
  refine ⟨j',fun i => e (marks j') (Fin.natAdd k i),?_⟩
  funext i
  refine Fin.addCases (fun u => ?_) (fun x => by simp) i
  change xor (marks j' (p (Fin.castAdd t u)))
    (xor (b (p (Fin.castAdd t u))) (Fin.append center (zero t) (Fin.castAdd t u))) =
      Fin.append a _ (Fin.castAdd t u)
  rw [hp,Fin.append_left,Fin.append_left]
  have atCenter : b (sel u) = xor (center u) (root u) := by
    rw [centerShape u]
    by_cases h : (axis u).val < 4
    · simp [sel,h]
    · have hbig : 12 ≤ k+t := hn.resolve_left (fun eq => h (lt_of_lt_of_eq (axis u).isLt eq))
      rw [centerZero _ hbig (by simp [sel,h]; omega)]
      simp [h]
  have atSel : marks j' (sel u) = decide (j.val = (axis u).val) := by
    by_cases h : (axis u).val < 4
    · rw [low j' _ (by simp [sel,h])]
      have eq : (perm j).val = (perm ⟨(axis u).val,h⟩).val ↔ j.val = (axis u).val := by
        constructor
        · intro he; exact congrArg Fin.val (perm.injective (Fin.ext he))
        · intro he; exact congrArg Fin.val (congrArg perm (Fin.ext he))
      simp [sel,h,j',eq]
    · have hbig : 12 ≤ k+t := hn.resolve_left (fun eq => h (lt_of_lt_of_eq (axis u).isLt eq))
      rw [zeros j' _ hbig (by simp [sel,h]; omega)]
      have hne : j.val ≠ (axis u).val := by have := j.isLt; omega
      simp [hne]
  rw [atCenter,atSel,← hj u]
  cases a u <;> cases center u <;> cases root u <;> decide

end Hypercube.OddSections
