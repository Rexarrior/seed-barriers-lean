import Hypercube.Charts
import Hypercube.FibreLabels12
import Hypercube.LayoutCost
import Hypercube.MarkedFamily
import Hypercube.OddGlue
import Hypercube.Even

/-! Four marked exterior seeds restore the deleted seed in the central face. -/
namespace Hypercube.Odd
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Fibres (Cube addressCode addressEquiv)

private theorem raw_bounded (a b c d : List ℕ) (x : ℕ) : Fibres.rawLabel a b c d x ≤ 4 := by
  unfold Fibres.rawLabel
  split_ifs <;> decide

/-- Apply the six-periodic suffix family to any of the three punctured address tables. -/
private theorem block (q k : ℕ) (hk : k = 4 ∨ k = 8 ∨ k = 12)
    (hn : k = 4 ∨ 12 ≤ k+6*q) (M : MarkedFamily.Family (k+6*q))
    (S : ℕ → Set (Cube (6*q))) (empty : S 0 = ∅)
    (nested : ∀ i j, i ≤ j → j < 4 → S i ⊆ S j)
    (perc : ∀ j ≤ 4, Percolates (hypercube (6*q)) j (S j))
    (one : (S 1).ncard = 1) (two : (S 2).ncard = Budget.two (6*q))
    (three : (S 3).ncard = Budget.three (6*q)) (four : (S 4).ncard ≤ Budget.target (6*q)) :
    m (hypercube (3+(k+6*q))) 4 ≤ Budget.target (3+(k+6*q)) := by
  obtain ⟨s,single⟩ := Set.ncard_eq_one.mp one
  have hEven : (k+6*q)%2 = 0 := by rcases hk with rfl|rfl|rfl <;> omega
  have glue := Budget.glue_cost ((k+6*q)/2)
  rw [show 2*((k+6*q)/2) = k+6*q by omega] at glue
  rw [show Budget.target (3+(k+6*q)) = Budget.target (k+6*q+3) by rw [Nat.add_comm 3], ← glue]
  rcases hk with rfl|rfl|rfl
  · let F := Fibres.cubeFrame (fun _ : Fin 0 => false) 4 (6*q)
    apply OddGlue.combine (by decide) (by decide) hn M S empty s single nested perc
      (Fibres.initial4 ∘ addressCode) (fun a => raw_bounded _ _ _ _ _)
      ((addressEquiv 4) ⟨3,by decide⟩) (by
        change Fibres.initial4 ((addressEquiv 4).symm ((addressEquiv 4) _)).val = 1
        rw [Equiv.symm_apply_apply]; exact Fibres.root4_one)
      (fun a => Fibres.helpers4 (addressCode a)) id Function.injective_id
      Alignment.shape4 Fibres.punctured4
    rw [← Fibres.layout_cost F, Fibres.layout4_cost S F empty, one, two, three]
    have h := Budget.labelled_cost q 4 (Or.inl rfl)
    norm_num at h
    rw [Nat.add_comm 4 (6*q)]
    omega
  · let F := Fibres.cubeFrame (fun _ : Fin 0 => false) 8 (6*q)
    apply OddGlue.combine (by decide) (by decide) hn M S empty s single nested perc
      (Fibres.initial8 ∘ addressCode) (fun a => raw_bounded _ _ _ _ _)
      ((addressEquiv 8) ⟨229,by decide⟩) (by
        change Fibres.initial8 ((addressEquiv 8).symm ((addressEquiv 8) _)).val = 1
        rw [Equiv.symm_apply_apply]; exact Fibres.root8_one)
      (fun a => Fibres.helpers8 (addressCode a)) id Function.injective_id
      Alignment.shape8 Fibres.punctured8
    rw [← Fibres.layout_cost F, Fibres.layout8_cost S F empty, one, two, three]
    have h := Budget.labelled_cost q 8 (Or.inr (Or.inl rfl))
    norm_num at h
    rw [Nat.add_comm 8 (6*q)]
    omega
  · let F := Fibres.cubeFrame (fun _ : Fin 0 => false) 12 (6*q)
    apply OddGlue.combine (by decide) (by decide) hn M S empty s single nested perc
      (Fibres.initial12 ∘ addressCode) (fun a => raw_bounded _ _ _ _ _)
      ((addressEquiv 12) ⟨201,by decide⟩) (by
        change Fibres.initial12 ((addressEquiv 12).symm ((addressEquiv 12) _)).val = 1
        rw [Equiv.symm_apply_apply]; exact Fibres.root12_one)
      (fun a => Fibres.helpers12 (addressCode a)) Alignment.perm12 Alignment.perm12_inj
      Alignment.shape12 Fibres.punctured12
    rw [← Fibres.layout_cost F, Fibres.layout12_cost S F empty, one, two, three]
    have h := Budget.labelled_cost q 12 (Or.inr (Or.inr rfl))
    norm_num at h
    rw [Nat.add_comm 12 (6*q)]
    omega

/-- The suffix comes from the ordinary even-dimensional construction and
includes the singleton suffix used by the fifteen-dimensional cube. -/
private theorem at_frame (q k : ℕ) (hk : k = 4 ∨ k = 8 ∨ k = 12)
    (hn : k = 4 ∨ 12 ≤ k+6*q) :
    m (hypercube (3+(k+6*q))) 4 ≤ Budget.target (3+(k+6*q)) := by
  have h4 : 4 ≤ k := by rcases hk with rfl|rfl|rfl <;> decide
  have he : _root_.Even (k+6*q) := by
    refine ⟨k/2+3*q,?_⟩
    rcases hk with rfl|rfl|rfl <;> omega
  obtain ⟨M⟩ := MarkedFamily.family (k+6*q) (by omega) he
  let D := Even.family q
  exact block q k hk hn M D.S D.zero D.nested D.percolates D.one D.two D.three D.four.le

/-- The selected four-, eight- or twelve-coordinate table applies to every
odd dimension from seventeen onward. -/
theorem upper (d : ℕ) (hd : 17 ≤ d) (ho : d % 2 = 1) :
    m (hypercube d) 4 ≤ Budget.target d := by
  obtain ⟨k,t,hk,_,ht,hdim⟩ := Budget.choose_frame d hd ho
  let q := t/6
  have htq : t = 6*q := by dsimp [q]; omega
  have eqd : d = 3+(k+6*q) := by omega
  rw [eqd]
  exact at_frame q k hk (Or.inr (by omega))

/-- The four-coordinate table uses only the four marked low bits in Q13. -/
theorem upper13 : m (hypercube 13) 4 ≤ Budget.target 13 :=
  at_frame 1 4 (Or.inl rfl) (Or.inl rfl)

/-- The twelve-coordinate table on the singleton suffix supplies Q15. -/
theorem upper15 : m (hypercube 15) 4 ≤ Budget.target 15 :=
  at_frame 0 12 (Or.inr (Or.inr rfl)) (Or.inr (by decide))

end Hypercube.Odd

