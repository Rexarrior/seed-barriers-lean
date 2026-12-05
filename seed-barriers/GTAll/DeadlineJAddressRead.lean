import GTAll.DeadlineScientificAddresses

namespace GTAll.Service
open Finset GTAll.Quenched
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

omit [Fintype V] in
private theorem rank_bit {f n : ℕ} (fill : PhysicalCell V f n → Bool) (P T : List (Event V))
    (e : Event V) (v : V) (i : Fin n) (rank : P.length=i.val)
    (unique : ((P++e::T).map Event.vertex).Nodup) :
    jPrivate fill (P++e::T) v e=fill (.inr (v,i)) := by
  have absent := (List.nodup_append.mp (by simpa only [List.map_append] using unique)).2.2
  have fresh : e.vertex∉P.map Event.vertex := fun h => (List.disjoint_iff_ne.mp absent) _ h _ (by simp) rfl
  simp [jPrivate,List.idxOf_append_of_not_mem fresh,rank,i.isLt]

omit [Fintype V] [DecidableEq C] in
private theorem full_mark_read (M : Model V C) (b : Edges V) {f n : ℕ}
    (fill : PhysicalCell V f n → Bool) (H : List (Event V)) (v : V) (i : Fin n)
    (unique : (H.map Event.vertex).Nodup) (inside : i.val<H.length) :
    let J := physicalJTape M b H (jPrivate fill H) (fun w j => fill (.inr (w,j))) v
    let pre := List.ofFn (fun k : Fin i.val => J (k.castLE i.isLt.le))
    J i=if (pre.filter id).length<M.threshold v then b s(H[i.val].vertex,v) else fill (.inr (v,i)) := by
  let P := H.take i.val
  let T := H.drop (i.val+1)
  let e := H[i.val]
  have len : P.length=i.val := by simp [P,min_eq_left inside.le]
  have decomp : P++e::T=H := by simp [P,e,T,List.getElem_cons_drop inside]
  have indexed := physical_mark_address_read M b P T e v (len.trans_lt i.isLt)
    (jPrivate fill H) (fun w j => fill (.inr (w,j)))
  dsimp only at indexed ⊢
  rw [decomp] at indexed
  have priv := rank_bit fill P T e v i len (decomp ▸ unique)
  rw [decomp] at priv
  rw [priv,Sym2.eq_swap (a:=v) (b:=e.vertex)] at indexed
  simpa only [len] using indexed

/-- Every slow-row bit reads exactly its reconstructed undirected address or the
private bit for that same target and individual service rank, including poststop. -/
theorem actual_J_reads_query (M : Model V C) (b : Edges V) (f n : ℕ) (s : State V C)
    (fill : PhysicalCell V f n → Bool) (v : V) (i : Fin n)
    (unique : ((lastTraceState M b f s).history.map Event.vertex).Nodup) :
    let cell : PhysicalCell V f n := .inr (v,i)
    physicalWord M b f n s fill cell=(actualQueries M b f n s fill cell).elim (fill cell)
      (fun a => b s(a.1,a.2)) := by
  let H := (lastTraceState M b f s).history
  let J := physicalJTape M b H (jPrivate fill H) (fun w k => fill (.inr (w,k))) v
  let pre := List.ofFn (fun k : Fin i.val => J (k.castLE i.isLt.le))
  by_cases reached : i.val<H.length
  · have idx : (H.map Event.vertex)[i.val]?=some H[i.val].vertex := by
      simp [List.getElem?_map,List.getElem?_eq_getElem reached]
    by_cases active : v∈M.slow ∧ v∉M.seed
    · have written (k : Fin n) : physicalWord M b f n s fill (.inr (v,k))=J k := by simp [physicalWord,active,J,H]
      have rd := full_mark_read M b fill H v i unique reached
      dsimp only
      simp only [actualQueries,queriedPair,show (lastTraceState M b f s).history=H from rfl,idx,
        active.1,active.2,not_false_eq_true,true_and,written]
      change J i=(if (pre.filter id).length<M.threshold v then some (H[i.val].vertex,v) else none).elim _ _
      split <;> rename_i choice <;> simpa [pre,J,choice] using rd
    · by_cases slow : v∈M.slow
      · have seed : v∈M.seed := by by_contra h; exact active ⟨slow,h⟩
        simp [physicalWord,actualQueries,queriedPair,←show H=(lastTraceState M b f s).history from rfl,idx,slow,seed]
      · simp [physicalWord,actualQueries,queriedPair,←show H=(lastTraceState M b f s).history from rfl,idx,slow]
  · have idx : (H.map Event.vertex)[i.val]?=none := List.getElem?_eq_none (by simpa using Nat.le_of_not_gt reached)
    have zero (r : ℕ) (hit pad : Event V → Bool) (L : List (Event V)) (k : ℕ) :
        (completeTarget r hit pad k L).length=L.length := by
      induction L generalizing k with
      | nil => rfl
      | cons e t ih => simp [completeTarget,ih]
    dsimp only
    simp only [actualQueries,queriedPair,show (lastTraceState M b f s).history=H from rfl,idx,Option.none_bind,Option.elim_none]
    change (if v∈M.slow ∧ v∉M.seed then J i else fill (.inr (v,i)))=_
    split
    · change ((completeTarget _ _ _ 0 H)[i.val]?).getD _=_
      rw [List.getElem?_eq_none (by simpa only [zero] using Nat.le_of_not_gt reached)]
      rfl
    · rfl

end GTAll.Service
