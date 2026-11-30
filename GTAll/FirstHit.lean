import GTAll.StoppedPartition

set_option autoImplicit false

namespace GTAll.HitTimes
open scoped Classical
open Finset Fintype

theorem first_le_of_hit (b : ℕ → Prop) [DecidablePred b] {H t : ℕ} (hi : t≤H) (hit : b t) : firstExcess b H≤t :=
  min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega),hit⟩))

theorem hit_at_first (b : ℕ → Prop) [DecidablePred b] {H : ℕ} (hi : firstExcess b H≤H) :
    b (firstExcess b H) := by
  have mem : firstExcess b H∈insert (H+1) ((range (H+1)).filter b) := min'_mem _ _
  rcases mem_insert.mp mem with eq|h
  · omega
  · exact (mem_filter.mp h).2

theorem first_same (b c : ℕ → Prop) [DecidablePred b] [DecidablePred c] {H t : ℕ}
    (ht : firstExcess b H=t) (hi : t≤H) (agree : ∀ j≤t,b j ↔ c j) : firstExcess c H=t := by
  have hb : b t := ht ▸ hit_at_first b (ht ▸ hi)
  have le := first_le_of_hit c hi ((agree t le_rfl).mp hb)
  have hc := hit_at_first c (le.trans hi)
  exact le_antisymm le (ht ▸ first_le_of_hit b (le.trans hi) ((agree _ le).mpr hc))

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

omit [DecidableEq I] [Fintype X] in
theorem aggregate_same {s u : Finset X} (su : s⊆u) (p : X → ℝ) {w y : I → X}
    (eq : ∀ i,observe u (w i)=observe u (y i)) : aggregate p s w=aggregate p s y := by
  apply Finset.sum_congr rfl
  intro i _; simp [score,(past_hit su (eq i))]

/-- The whole first-crossing fibre consists of precisely one Cartesian
    product of per-row history cells. Crossing decisions may use any
    observable predicate (in particular either squared or signed deviations). -/
theorem first_cross_cell (s : ℕ → Finset X) (mono : Monotone s) (b : ℕ → (I → X) → Bool) (H : ℕ)
    (obs : ∀ t w y,(∀ i,observe (s t) (w i)=observe (s t) (y i)) → b t w=b t y)
    (w : I → X) :
    let rank := fun z => firstExcess (fun t => b t z=true) H
    let tag := fun z => (rank z,fun i => observe (s (rank z)) (z i))
    rank w≤H → univ.filter (fun z => tag z=tag w)=piFinset (hitCell (s (rank w)) w) := by
  let rank := fun z => firstExcess (fun t => b t z=true) H
  let tag := fun z => (rank z,fun i => observe (s (rank z)) (z i))
  change rank w≤H → univ.filter (fun z => tag z=tag w)=piFinset (hitCell (s (rank w)) w)
  intro hi; ext y
  simp only [mem_filter,mem_univ,true_and,same_cell]
  constructor
  · intro eq
    have t : rank y=rank w := congrArg Prod.fst eq
    have v : (fun i => observe (s (rank y)) (y i))=(fun i => observe (s (rank w)) (w i)) := congrArg Prod.snd eq
    rw [t] at v
    exact fun i => (congrFun v i).symm
  · intro seen
    have agree (j) (le : j≤rank w) : b j w=b j y := by
      apply obs; intro i
      by_cases hit : w i∈s j
      · have inBoth := (past_hit (mono le) (seen i)).mp hit
        have eq := seen i
        simp [observe,(mono le) hit,(mono le) inBoth] at eq
        rw [eq]
      · have no : y i∉s j := fun h => hit ((past_hit (mono le) (seen i)).mpr h)
        simp [observe,hit,no]
    have t : rank y=rank w := first_same _ _ rfl hi (fun j le => by rw [agree j le])
    change (rank y,fun i => observe (s (rank y)) (y i))=(rank w,fun i => observe (s (rank w)) (w i))
    rw [t]; exact Prod.ext rfl (funext (fun i => (seen i).symm))

end GTAll.HitTimes
