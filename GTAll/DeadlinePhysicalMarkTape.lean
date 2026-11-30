import GTAll.DeadlinePhysicalBirthCount
import GTAll.HybridRanks
import GTAll.MixedEdgePrefix

namespace GTAll.Service
open Finset GTAll.Quenched
open Classical

private theorem completion_take {α : Type*} (r : ℕ) (hit pad : α → Bool) (l : List α) (s k : ℕ) :
    (completeTarget r hit pad s l).take k=completeTarget r hit pad s (l.take k) := by
  induction l generalizing s k with
  | nil => simp [completeTarget]
  | cons a t ih => cases k <;> simp [completeTarget,ih]

private theorem completion_length {α : Type*} (r : ℕ) (hit pad : α → Bool) (l : List α) (s : ℕ) :
    (completeTarget r hit pad s l).length=l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons a t ih => simp [completeTarget,ih]

private def extendTape (l : List Bool) {n : ℕ} (pad : Fin n → Bool) (i : Fin n) :=
  l[i.val]?.getD (pad i)

private theorem count_tape_prefix (l : List Bool) {n : ℕ} (pad : Fin n → Bool) (k : ℕ)
    (inside : k≤l.length) (room : k≤n) :
    (univ.filter (fun i : Fin n => i.val<k ∧ extendTape l pad i=true)).card=((l.take k).filter id).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    have old := ih (by omega) (by omega)
    let i : Fin n := ⟨k,by omega⟩
    let B (h : ℕ) := univ.filter (fun j : Fin n => j.val<h ∧ extendTape l pad j=true)
    have lt : k<l.length := by omega
    have bit : extendTape l pad i=l[k] := by simp [extendTape,i,List.getElem?_eq_getElem lt]
    have fresh : i∉B k := by simp [B,i]
    change (B (k+1)).card=_
    change (B k).card=_ at old
    rw [List.take_succ_eq_append_getElem lt,List.filter_append,List.length_append]
    by_cases flag : l[k]=true
    · have on : extendTape l pad i=true := bit.trans flag
      have step : B (k+1)=insert i (B k) := by
        ext j; simp only [B,mem_filter,mem_univ,true_and,mem_insert]
        constructor
        · rintro ⟨hj,hb⟩
          by_cases eq : j.val=k
          · exact Or.inl (Fin.ext eq)
          · exact Or.inr ⟨by omega,hb⟩
        · rintro (rfl|⟨hj,hb⟩)
          · exact ⟨Nat.lt_succ_self _,on⟩
          · exact ⟨by omega,hb⟩
      simp [step,fresh,old,flag]
    · have step : B (k+1)=B k := by
        ext j; simp only [B,mem_filter,mem_univ,true_and]
        constructor
        · rintro ⟨hj,hb⟩
          have diff : j.val≠k := fun h => flag (bit.symm.trans ((show j=i from Fin.ext h) ▸ hb))
          exact ⟨by omega,hb⟩
        · rintro ⟨hj,hb⟩; exact ⟨by omega,hb⟩
      simp [step,old,flag]

variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- This J array is completed once from the entire original trace.
Every reached component-complete checkpoint reads a prefix of this
same array. Postbirth and poststop fillers are arbitrary in this
pointwise identity. -/
noncomputable def physicalJTape (M : Model V C) (b : Edges V) (H : List (Event V)) {n : ℕ}
    (bornPad : V → Event V → Bool) (stopPad : V → Fin n → Bool) (v : V) := extendTape
      (completeTarget (M.threshold v) (fun e => b s(v,e.vertex)) (bornPad v) 0 H) (stopPad v)

/-- Identification with the exact indexed J count used in the hybrid
formula at every reached vertex-service rank of a single original run. -/
theorem actual_queue_from_full_J (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (pos : ∀ v∈M.slow,0<M.threshold v) (b : Edges V) (f k : ℕ) (le : k≤f)
    (pad : V → Event V → Bool) (post : V → Fin (Fintype.card V) → Bool) :
    let init := initial order ∅
    let state (t) := (bundles M ∅ ∅ b t init).foldl (appendBundle M) init
    let J := physicalJTape M b (state f).history pad post
    (waitingSet M ∅ b (state k)).card+(state k).services=(M.slow∩M.seed).card+
      (bornOutside M.slow M.seed M.threshold (Fintype.card V) J (state k).history.length).card := by
  let init := initial order (∅ : Finset C)
  let qs (t : ℕ) := bundles M ∅ ∅ b t init
  let state (t : ℕ) := (qs t).foldl (appendBundle M) init
  have p : qs k<+:qs f := by
    change bundles M ∅ ∅ b k init<+:_; rw [trace_cut_fuel M ∅ ∅ b init f k le]; exact List.take_prefix _ _
  obtain ⟨tail,eq⟩ := p
  have hist : (state k).history<+:(state f).history := by
    change (state k).history<+:((qs f).foldl (appendBundle M) init).history
    rw [←eq,List.foldl_append]; exact history_grows M (state k) tail
  let r := (state k).history.length
  have room : r≤Fintype.card V := by
    have nd := (valid_prefix M g ∅ ∅ b k init (initial_valid M order ∅ unique fixed) _ List.prefix_rfl).unique
    simpa [r,state,qs] using nd.length_le_card
  have hl : (state f).history.take r=(state k).history := by
    obtain ⟨t,eq⟩ := hist
    rw [←eq]; simp [r]
  have cnt (v : V) := count_tape_prefix (completeTarget (M.threshold v) (fun e => b s(v,e.vertex))
    (pad v) 0 (state f).history) (post v) r (by rw [completion_length]; exact hist.length_le) room
  simp only [completion_take,hl] at cnt
  have old := physical_completed_birth_count M g order unique fixed pos b k pad
  apply old.trans
  congr 2
  apply Finset.filter_congr
  intro v _
  exact (congrArg (fun t => M.threshold v≤t) (cnt v)).symm.to_iff

end GTAll.Service
