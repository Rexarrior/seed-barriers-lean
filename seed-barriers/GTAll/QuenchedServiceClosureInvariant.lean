import GTAll.QuenchedOrdinaryClosureSaturation
import GTAll.ContactClosure
import GTAll.ServiceLedger
namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- Every recorded service stays inside a fixed bootstrap-closed set, across
all bundles and even when the final bundle crosses a numerical cap.
Distinct prior service labels count once per actual graph neighbour. -/
theorem service_labels_in_closed_set (M : Model V C) (g : Geometry M) (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : Edges V) (A : Finset V) (fixed : step G M.threshold A=A) (seed : M.seed⊆A)
    (edge : ∀ u∈M.slow,∀ v,u≠v → b s(u,v)=true → G.Adj u v)
    (spread : ∀ u∈A,∀ w v c,M.component w=some c → M.component v=some c → G.Adj u w → v∈A)
    (T : Finset V) (blocked : Finset C) (f : ℕ) (s : State V C) (valid : Valid M s)
    (start : ∀ e∈s.history,e.vertex∈A) :
    ∀ e∈((bundles M T blocked b f s).foldl (appendBundle M) s).history,e.vertex∈A := by
  induction f generalizing s with
  | zero => exact start
  | succ f ih =>
    rw [bundles]
    split
    · exact start
    · rename_i q take
      rw [List.foldl_cons]
      apply ih _ (valid_step M g T blocked b s valid take)
      obtain ⟨slow,_,fresh,_,_,_,hits,size⟩ := scheduled_properties M T blocked b s take
      let u := q.source.vertex
      have inA : u∈A := by
        by_cases seeded : u∈M.seed
        · exact seed seeded
        let P := parents M.threshold b s.history u
        let N := (P.map Event.vertex).toFinset
        have card : N.card=M.threshold u := by
          rw [List.toFinset_card_of_nodup (parents_distinct _ _ _ _ valid.unique),List.length_map]
          exact size seeded
        have incl : N⊆G.neighborFinset u ∩ A := by
          intro v hv
          obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          have pe := List.mem_filter.mp (List.mem_of_mem_take he)
          have ne : u≠e.vertex := fun eq => fresh (List.mem_map.mpr ⟨e,pe.1,eq.symm⟩)
          exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (edge u slow _ ne (by simpa using pe.2)),start e pe.1⟩
        rw [←fixed]
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,card ▸ card_le_card incl⟩)
      intro e he
      rcases List.mem_append.mp he with old | now
      · exact start _ old
      · rcases List.mem_cons.mp now with ident | expanded
        · simpa only [ident] using inA
        · obtain ⟨a,ha,ex⟩ := List.mem_flatMap.mp expanded
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ex
          have contact := entering_contact M.component u b blocked M.scan s.seen (hits ▸ ha)
          have ne : u≠a.2 := by
            intro eq
            exact Option.noConfusion ((g.slow u slow).symm.trans ((congrArg M.component eq).trans contact.1))
          exact spread u inA a.2 v a.1 contact.1 ((g.walk_mem _ _ _).mp hv) (edge u slow _ ne contact.2.1)
end GTAll.Service
