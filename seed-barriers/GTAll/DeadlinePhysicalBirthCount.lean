import GTAll.PhysicalBirthPadding
import GTAll.DeadlinePhysicalCalendar
import GTAll.CountedSources

namespace GTAll.Service
open Finset GTAll.Quenched
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

private def servedHaveBirth (M : Model V C) (b : Edges V) (s : State V C) :=
  ∀ v∈M.slow∩labels s.history, (birth M.seed M.threshold b s.history v).isSome=true

private theorem served_birth_preserved (M : Model V C) (g : Geometry M) (b : Edges V)
    (s : State V C) (ok : servedHaveBirth M b s) (q : Bundle V C) (step : next M ∅ ∅ b s=some q) :
    servedHaveBirth M b (appendBundle M s q) := by
  intro v hv
  obtain ⟨slow,hist⟩ := mem_inter.mp hv
  have pre : (birth M.seed M.threshold b s.history v).isSome=true := by
    obtain ⟨e,he,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hist)
    rcases List.mem_append.mp he with old|new
    · exact ok v (mem_inter.mpr ⟨slow,List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,old,eq⟩)⟩)
    · rcases List.mem_cons.mp new with same|ordinary
      · have active := (physical_minimum_gap M ∅ ∅ b s q 0 step).1
        simpa only [←eq,same] using (mem_filter.mp active).2.2.2
      · obtain ⟨a,_,h⟩ := List.mem_flatMap.mp ordinary
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
        have comp := (g.walk_mem a.1 a.2 w).mp hw
        change w=v at eq
        rw [eq,g.slow v slow] at comp
        contradiction
  obtain ⟨t,born⟩ := Option.isSome_iff_exists.mp pre
  exact Option.isSome_iff_exists.mpr ⟨t,persist_birth M.seed M.threshold b s.history _ v born⟩

private theorem served_birth_final (M : Model V C) (g : Geometry M) (b : Edges V)
    (f : ℕ) (s : State V C) (ok : servedHaveBirth M b s) :
    servedHaveBirth M b ((bundles M ∅ ∅ b f s).foldl (appendBundle M) s) := by
  induction f generalizing s with
  | zero => exact ok
  | succ f ih =>
    cases step : next M ∅ ∅ b s with
    | none => simpa [bundles,step] using ok
    | some q => simpa [bundles,step] using ih _ (served_birth_preserved M g b s ok q step)

/-- At every physical checkpoint the true number waiting plus the count
of outside services already performed equals the outside seed count plus
the number of completed nonseed J rows crossing their threshold. All
original parent services, including individual ordinary completions, enter
each row. Postbirth filler bits may take arbitrary values. -/
theorem physical_completed_birth_count (M : Model V C) (g : Geometry M)
    (order : List (C × V)) (unique : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1) (positive : ∀ v∈M.slow,0<M.threshold v)
    (b : Edges V) (f : ℕ) (pad : V → Event V → Bool) :
    let s := initial order ∅
    let a := (bundles M ∅ ∅ b f s).foldl (appendBundle M) s
    (waitingSet M ∅ b a).card+a.services=(M.slow∩M.seed).card+
      ((M.slow \ M.seed).filter (fun v => M.threshold v≤((completeTarget (M.threshold v)
        (fun e => b s(v,e.vertex)) (pad v) 0 a.history).filter id).length)).card := by
  let s := initial order (∅ : Finset C)
  let qs := bundles M ∅ ∅ b f s
  let a := qs.foldl (appendBundle M) s
  let B := M.slow.filter (fun v => (birth M.seed M.threshold b a.history v).isSome=true)
  let D := M.slow∩labels a.history
  let U := (M.slow \ M.seed).filter (fun v => M.threshold v≤((completeTarget (M.threshold v)
    (fun e => b s(v,e.vertex)) (pad v) 0 a.history).filter id).length)
  have none := initial_no_slow M g order fixed ∅
  have ok : servedHaveBirth M b s := by intro v hv; rw [show M.slow∩labels s.history=∅ from none] at hv; simp at hv
  have sub : D⊆B := fun v h => mem_filter.mpr ⟨(mem_inter.mp h).1,served_birth_final M g b f s ok v h⟩
  have d : D.card=a.services := by
    have trace := exactly_slow_sources M g ∅ ∅ b f s
    have nod := service_counts_distinct M g ∅ ∅ b f s (initial_valid M order ∅ unique fixed)
    have nod' : ((qs.map Bundle.source).map Event.vertex).Nodup := by simpa [qs,List.map_map,Function.comp_def] using nod
    change (M.slow∩labels (qs.foldl (appendBundle M) s).history).card=_
    rw [show M.slow∩labels (qs.foldl (appendBundle M) s).history=labels (qs.map Bundle.source) by
      simpa [qs,s,none] using trace,labels,List.toFinset_card_of_nodup nod',List.length_map,List.length_map]
    change qs.length=(qs.foldl (appendBundle M) s).services
    rw [final_service_count]; simp [s,initial]
  have wait : waitingSet M ∅ b a=B \ D := by
    ext v
    simp [waitingSet,B,D,labels]
    tauto
  have born : B=(M.slow∩M.seed)∪U := by
    ext v
    by_cases slow : v∈M.slow
    · by_cases sv : v∈M.seed
      · simp [B,U,slow,sv,birth]
      · simp [B,U,slow,sv,completed_birth_iff M.seed M.threshold b a.history v sv (positive v slow) (pad v)]
    · simp [B,U,slow]
  have disj : Disjoint (M.slow∩M.seed) U := Finset.disjoint_left.mpr (fun _ h w =>
    (mem_sdiff.mp (mem_filter.mp w).1).2 (mem_inter.mp h).2)
  change (waitingSet M ∅ b a).card+a.services=_
  rw [wait,←d,card_sdiff_add_card_eq_card sub,born,card_union_of_disjoint disj]

end GTAll.Service
