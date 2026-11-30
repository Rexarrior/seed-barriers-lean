import GTAll.DeadlineQueryInjection

namespace GTAll.Service
open Finset GTAll.Quenched
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

omit [Fintype V] in
theorem U_query_spec (M : Model V C) {f n : ℕ} (init : Finset C)
    (obsList : List (ObservedBundle V C)) (L : List V) (w : PhysicalCell V f n → Bool)
    (i : Fin f) (v u t : V) (q : queriedPair M init obsList L w (.inl (i,v))=some (u,t)) :
    v=t ∧ (obsList.map Prod.fst)[i.val]?=some u ∧
      ∃ c,M.component v=some c ∧ c∉observedSeen init obsList i.val := by
  cases a : obsList[i.val]? with
  | none => simp [queriedPair,a] at q
  | some z =>
    cases m : M.component v with
    | none => simp [queriedPair,a,m] at q
    | some c =>
      by_cases fresh : c∉observedSeen init obsList i.val
      · simp [queriedPair,a,m,fresh] at q
        exact ⟨q.2,by simp [List.getElem?_map,a,q.1],c,rfl,fresh⟩
      · simp [queriedPair,a,m,fresh] at q

omit [Fintype V] in
theorem J_query_spec (M : Model V C) {f n : ℕ} (init : Finset C)
    (obsList : List (ObservedBundle V C)) (L : List V) (w : PhysicalCell V f n → Bool)
    (v : V) (i : Fin n) (u t : V) (q : queriedPair M init obsList L w (.inr (v,i))=some (u,t)) :
    v=t ∧ L[i.val]?=some u ∧ v∈M.slow ∧ v∉M.seed ∧
      ((List.ofFn (fun k : Fin i.val => w (.inr (v,k.castLE i.isLt.le)))).filter id).length<M.threshold v := by
  cases a : L[i.val]? with
  | none => simp [queriedPair,a] at q
  | some z =>
    simp only [queriedPair,a,Option.some_bind] at q
    split at q
    · rename_i need
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj q)
      exact ⟨rfl,rfl,need⟩
    · contradiction

omit [Fintype V] [LinearOrder V] in
private theorem distinct_read_positions {L : List V} (uniq : L.Nodup) {i j : ℕ} {u : V}
    (a : L[i]?=some u) (b : L[j]?=some u) : i=j := by
  obtain ⟨hi,h⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hj,h'⟩ := List.getElem?_eq_some_iff.mp b
  exact uniq.getElem_inj_iff.mp (h.trans h'.symm)

omit [Fintype V] in
/-- Each ordered scientific edge has at most one destination in the joint U/J
word, including all individual ordinary service positions. -/
theorem original_directed_queries_unique (M : Model V C) (g : Geometry M) {f n : ℕ} (init : Finset C)
    (obsList : List (ObservedBundle V C)) (L : List V) (w : PhysicalCell V f n → Bool)
    (outs : (obsList.map Prod.fst).Nodup) (all : L.Nodup) :
    ∀ i j u v,queriedPair M init obsList L w i=some (u,v) →
      queriedPair M init obsList L w j=some (u,v) → i=j := by
  rintro (⟨i,t⟩|⟨t,i⟩) (⟨j,t'⟩|⟨t',j⟩) u v a b
  · obtain ⟨rfl,p,_⟩ := U_query_spec M init obsList L w i t u v a
    obtain ⟨eq,p',_⟩ := U_query_spec M init obsList L w j t' u t b
    exact congrArg Sum.inl (Prod.ext (Fin.ext (distinct_read_positions outs p p')) eq.symm)
  · obtain ⟨rfl,_,c,mem,_⟩ := U_query_spec M init obsList L w i t u v a
    obtain ⟨eq,_,slow,_⟩ := J_query_spec M init obsList L w t' j u t b
    have no := g.slow t' slow
    rw [eq,mem] at no
    contradiction
  · obtain ⟨rfl,_,slow,_⟩ := J_query_spec M init obsList L w t i u v a
    obtain ⟨eq,_,c,mem,_⟩ := U_query_spec M init obsList L w j t' u t b
    rw [eq,g.slow t slow] at mem
    contradiction
  · obtain ⟨rfl,p,_⟩ := J_query_spec M init obsList L w t i u v a
    obtain ⟨eq,p',_⟩ := J_query_spec M init obsList L w t' j u t b
    exact congrArg Sum.inr (Prod.ext eq.symm (Fin.ext (distinct_read_positions all p p')))

end GTAll.Service
