import GTAll.DeadlineScientificAddresses

namespace GTAll.Service
open Finset GTAll.Quenched
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- Exact row and pre-service state at any original outside rank. Empty and
saturated obsLists return no row beyond their physical end. -/
theorem original_column_at (M : Model V C) (b : Edges V) (pad : ℕ → V → Bool)
    (f i : ℕ) (s : State V C) :
    let qs := bundles M ∅ ∅ b f s
    (physicalUColumns M b pad f s)[i]?=qs[i]?.map
      (fun q => physicalUColumn M b pad ((qs.take i).foldl (appendBundle M) s) q) := by
  induction f generalizing i s with
  | zero => simp [physicalUColumns,bundles]
  | succ f ih =>
    cases eq : next M ∅ ∅ b s with
    | none => simp [physicalUColumns,bundles,eq]
    | some q =>
      cases i with
      | zero => simp [physicalUColumns,bundles,eq]
      | succ i => simpa only [physicalUColumns,bundles,eq,List.getElem?_cons_succ,
          List.take_succ_cons,List.foldl_cons] using ih i (appendBundle M s q)

omit [Fintype V] in
theorem fold_contact_seen (M : Model V C) (s : State V C) (qs : List (Bundle V C)) :
    (qs.foldl (appendBundle M) s).seen=s.seen ∪ (qs.flatMap (fun q => q.hits.map Prod.fst)).toFinset := by
  induction qs generalizing s with
  | nil => simp
  | cons q qs ih => simp [ih,appendBundle,union_assoc]

/-- Postentry, inactive and poststop U bits read their destination's private
address. Before entry the bit reads the edge from the actual outside source
to the individual ordinary vertex at its true original service index. -/
theorem actual_U_reads_query (M : Model V C) (b : Edges V) (f n : ℕ) (s : State V C)
    (zero : s.services=0) (fill : PhysicalCell V f n → Bool) (i : Fin f) (v : V) :
    let cell : PhysicalCell V f n := .inl (i,v)
    physicalWord M b f n s fill cell=(actualQueries M b f n s fill cell).elim (fill cell)
      (fun a => b s(a.1,a.2)) := by
  let qs := bundles M ∅ ∅ b f s
  let st := (qs.take i.val).foldl (appendBundle M) s
  let obsList := qs.map bundleObservation
  have eq := original_column_at M b (uPrivate fill) f i.val s
  change (physicalUColumns M b (uPrivate fill) f s)[i.val]?=qs[i.val]?.map
    (fun q => physicalUColumn M b (uPrivate fill) st q) at eq
  have seen : observedSeen s.seen obsList i.val=st.seen := by
    simp [observedSeen,st,obsList,fold_contact_seen,←List.map_take,List.flatMap_map,Function.comp_def,bundleObservation]
  by_cases reached : i.val<qs.length
  · let q := qs[i.val]
    have present : qs[i.val]?=some q := List.getElem?_eq_getElem reached
    have obs : obsList[i.val]?=some (bundleObservation q) := by simp [obsList,List.getElem?_map,present]
    have rank : st.services=i.val := by simp [st,final_service_count,zero,min_eq_left reached.le]
    change ((physicalUColumns M b (uPrivate fill) f s)[i.val]?).getD (uPrivate fill i.val) v=_
    rw [eq,present]
    change physicalUColumn M b (uPrivate fill) st q v=
      (queriedPair M s.seen obsList _ _ (.inl (i,v))).elim _ _
    cases member : M.component v with
    | none => simp [physicalUColumn,queriedPair,member,obs,rank,uPrivate,i.isLt]
    | some c =>
      by_cases old : c∈st.seen <;>
        simp [physicalUColumn,queriedPair,member,obs,seen,old,rank,uPrivate,i.isLt,bundleObservation]
  · have miss : qs[i.val]?=none := List.getElem?_eq_none (Nat.le_of_not_gt reached)
    have obs : obsList[i.val]?=none := by simp [obsList,List.getElem?_map,miss]
    change ((physicalUColumns M b (uPrivate fill) f s)[i.val]?).getD (uPrivate fill i.val) v=
      (queriedPair M s.seen obsList _ _ (.inl (i,v))).elim _ _
    simp [eq,miss,queriedPair,obs,uPrivate,i.isLt]

end GTAll.Service
