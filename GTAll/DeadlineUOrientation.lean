import GTAll.DeadlineDirectedQueries
import GTAll.DeadlineUAddressRead

namespace GTAll.Service
open Finset GTAll.Quenched
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

omit [Fintype V] in
private theorem first_before_unseen (A B : List V) (u v : V) (new : u∉A) (fresh : v∉A) (ne : u≠v) :
    (A++u::B).idxOf u<(A++u::B).idxOf v := by
  have ne' : v≠u := Ne.symm ne
  simp [List.idxOf_append_of_not_mem new,List.idxOf_append_of_not_mem fresh,List.idxOf_cons,ne,ne']

/-- Every actual U scientific edge points strictly forward in the full original
vertex-service order. The component has not entered at the start of that outside
service, even if it enters later within that same bundle. -/
theorem actual_U_query_forward (M : Model V C) (g : Geometry M) (b : Edges V)
    (f n : ℕ) (s : State V C) (valid : Valid M s) (fill : PhysicalCell V f n → Bool)
    (i : Fin f) (v u t : V) (query : actualQueries M b f n s fill (.inl (i,v))=some (u,t)) :
    let L := (lastTraceState M b f s).history.map Event.vertex
    L.idxOf u<L.idxOf t := by
  let qs := bundles M ∅ ∅ b f s
  let trace := qs.map bundleObservation
  obtain ⟨rfl,read,c,member,fresh⟩ := U_query_spec M _ _ _ _ i v u t query
  change (trace.map Prod.fst)[i.val]?=some u at read
  obtain ⟨lt,id⟩ := List.getElem?_eq_some_iff.mp read
  have inside : i.val<qs.length := by simpa [trace] using lt
  let q := qs[i.val]
  let pre := qs.take i.val
  let st := pre.foldl (appendBundle M) s
  have label : q.source.vertex=u := by simpa [q,trace,bundleObservation] using id
  have included : pre++[q]<+:qs := by rw [show pre++[q]=qs.take (i.val+1) from (List.take_succ_eq_append_getElem inside).symm]; exact List.take_prefix _ _
  have step := (prefix_next M ∅ ∅ b f s pre included).1
  have info := scheduled_properties M ∅ ∅ b st step
  have sourceFresh : q.source.vertex∉st.history.map Event.vertex := info.2.2.1
  have verified := valid_prefix M g ∅ ∅ b f s valid pre (List.take_prefix _ _)
  have seen : observedSeen s.seen trace i.val=st.seen := by
    simp [observedSeen,st,pre,trace,fold_contact_seen,←List.map_take,List.flatMap_map,Function.comp_def,bundleObservation]
  change c∉observedSeen s.seen trace i.val at fresh
  rw [seen] at fresh
  have clean : v∉st.history.map Event.vertex := by
    rintro h
    obtain ⟨e,he,eq⟩ := List.mem_map.mp h
    exact fresh (verified.seen e he c (eq ▸ member))
  have ne : q.source.vertex≠v := by
    intro eq
    have off := g.slow q.source.vertex info.1
    rw [eq,member] at off
    contradiction
  obtain ⟨tail,split⟩ := included
  have pref : (appendBundle M st q).history<+:(lastTraceState M b f s).history := by
    change _<+:(qs.foldl (appendBundle M) s).history
    rw [←split,List.foldl_append,List.foldl_append]
    exact history_grows M (appendBundle M st q) tail
  obtain ⟨endPart,heq⟩ := pref
  rw [←heq,←label]
  let ord := (expand M.walk q.source.time q.source.score q.hits).map Event.vertex
  simpa [appendBundle,List.append_assoc,ord] using
    first_before_unseen (st.history.map Event.vertex) (ord++endPart.map Event.vertex) q.source.vertex v sourceFresh clean ne

end GTAll.Service
