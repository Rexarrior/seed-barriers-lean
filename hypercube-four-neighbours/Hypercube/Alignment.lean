import Hypercube.Dynamics
import Mathlib.Logic.Equiv.Fintype
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

namespace Hypercube.Alignment
abbrev Cube (d : ℕ) := Fin d → Bool
def zero (n : ℕ) : Cube n := fun _ => false

def change (p : Equiv.Perm (Fin n)) (c : Cube n) : Cube n ≃ Cube n where
  toFun x i := xor (x (p i)) (c i)
  invFun x i := xor (x (p.symm i)) (c (p.symm i))
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem change_adj (p : Equiv.Perm (Fin n)) (c : Cube n) {x y : Cube n}
    (h : (hypercube n).Adj x y) : (hypercube n).Adj (change p c x) (change p c y) := by
  have hd : DiffOne x y := by
    rcases h.2 with he | ⟨i,hi,ho⟩
    · exact he
    · exact ⟨i,Ne.symm hi,fun j hj => (ho j hj).symm⟩
  obtain ⟨i,hi,ho⟩ := hd
  refine ⟨(change p c).injective.ne h.ne, Or.inl ⟨p.symm i,?_,?_⟩⟩
  · simpa [change] using hi
  · intro j hj
    have H : p j ≠ i := fun e => hj ((Equiv.eq_symm_apply _).2 e)
    simp [change,ho _ H]

theorem change_back_adj (p : Equiv.Perm (Fin n)) (c : Cube n) {x y : Cube n}
    (h : (hypercube n).Adj x y) :
    (hypercube n).Adj ((change p c).symm x) ((change p c).symm y) :=
  change_adj p.symm (fun i => c (p.symm i)) h

/-- A chart uses the first four coordinates of the old marked construction and,
when needed, some of the final eight coordinates common to its four marks. -/
theorem chart {k t : ℕ} (h4 : 4 ≤ k) (h12 : k ≤ 12) (hn : k = 4 ∨ 12 ≤ k+t)
    (marks : Fin 4 → Cube (k+t))
    (low : ∀ j (i : Fin (k+t)), i.val < 4 → marks j i = decide (j.val = i.val))
    (zeros : ∀ j (i : Fin (k+t)), 12 ≤ k+t → k+t-8 ≤ i.val → marks j i = false)
    (q : Fin k → Fin k) (hq : Function.Injective q) (root : Cube k)
    (helpers : Cube k → Prop)
    (shape : ∀ a, helpers a → ∃ j : Fin 4, ∀ i, xor (a i) (root i) = decide (j.val = (q i).val)) :
    ∃ e : Cube (k+t) ≃ Cube (k+t),
      (∀ {x y}, (hypercube _).Adj x y → (hypercube _).Adj (e.symm x) (e.symm y)) ∧
      ∀ a, helpers a → ∃ j s, e (marks j) = Fin.append a s := by
  let sel (i : Fin k) : Fin (k+t) :=
    ⟨if (q i).val < 4 then (q i).val else t + (q i).val,by split <;> have := (q i).isLt <;> omega⟩
  have inj : Function.Injective sel := by
    intro i j h
    apply hq
    apply Fin.ext
    have he := congrArg Fin.val h
    change (if (q i).val < 4 then _ else _) = (if (q j).val < 4 then _ else _) at he
    split at he <;> split at he <;> omega
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (Fin.castAdd t : Fin k → Fin (k+t)) sel
    (by intro a b h; exact Fin.ext (congrArg (fun i : Fin (k+t) => i.val) h)) inj
  let c : Cube (k+t) := Fin.append root (zero t)
  refine ⟨change p c,change_back_adj p c,?_⟩
  intro a ha
  obtain ⟨j,hj⟩ := shape a ha
  refine ⟨j,fun i => change p c (marks j) (Fin.natAdd k i),?_⟩
  funext i
  refine Fin.addCases (fun b => ?_) (fun x => by simp) i
  simp only [change, Equiv.coe_fn_mk, hp,c,Fin.append_left]
  have atSel : marks j (sel b) = decide (j.val = (q b).val) := by
    by_cases h : (q b).val < 4
    · rw [low j _ (by simpa [sel,h] using h)]
      simp [sel,h]
    · have hbig : 12 ≤ k+t := hn.resolve_left (fun e => h (lt_of_lt_of_eq (q b).isLt e))
      rw [zeros j _ hbig (by change k+t-8 ≤ (if _ then _ else _); simp [h]; omega)]
      have ne : j.val ≠ (q b).val := by have := j.isLt; omega
      simp [ne]
  rw [atSel, ← hj b]
  simp
end Hypercube.Alignment
