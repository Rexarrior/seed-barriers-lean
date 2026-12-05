import GTAll.ContactClosure
import GTAll.RecursiveWitness

namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- This certificate carries the scheduled time through a change of graph:
    preserving each support edge forces the same service by that time in the
    full physical process on the new undirected graph. -/
def Timed (M : Model V C) (order : List (C × V)) (b : Edges V) (e : Event V) : Prop :=
  ∃ W : Finset (Sym2 V), (∀ i∈W,b i=true) ∧ W.card≤e.score ∧
    ∀ y : Edges V,(∀ i∈W,y i=true) → ServedBy M order y e.time e.vertex

private theorem actual_times (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (s : State V C) {q : Bundle V C} (take : next M T blocked b s=some q) :
    ∃ z,birth M.seed M.threshold b s.history q.source.vertex=some z ∧ q.source.time=z+M.delay q.source.vertex := by
  have mem := (scheduled_le_all M T blocked b s take).1
  exact ((calendar_slot_iff _ _ _ _ _ _ _ _).mp mem).2.2.2

omit [Fintype V] [DecidableEq C] in
private theorem parent_not_later (M : Model V C) (b : Edges V) (H : List (Event V)) (u : V)
    {z : ℝ} (ns : u∉M.seed) (born : birth M.seed M.threshold b H u=some z)
    (chron : H.Pairwise (fun a b => a.time≤b.time)) :
    ∀ a∈parents M.threshold b H u,a.time≤z := by
  unfold birth at born
  simp only [if_neg ns] at born
  split at born
  · obtain ⟨last,hl,eq⟩ := Option.map_eq_some'.mp born
    obtain ⟨pre,decomp⟩ := List.getLast?_eq_some_iff.mp hl
    have sorted := chron.sublist ((List.take_sublist _ _).trans List.filter_sublist :
      (parents M.threshold b H u).Sublist H)
    change (parents M.threshold b H u).Pairwise (fun a b => a.time≤b.time) at sorted
    rw [decomp] at sorted ⊢
    intro a ha
    rcases List.mem_append.mp ha with prev | final
    · exact ((List.pairwise_append.mp sorted).2.2 _ prev _ List.mem_cons_self).trans_eq eq
    · obtain rfl := List.mem_singleton.mp final
      exact eq.le
  · contradiction

theorem timed_scheduled_source (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (delay : ∀ u∈M.slow,0≤M.delay u) (positive : ∀ u∈M.slow,0<M.threshold u)
    (T : Finset V) (blocked : Finset C) (b : Edges V) (s : State V C)
    (uniq : (s.history.map Event.vertex).Nodup)
    (chron : s.history.Pairwise (fun a b => a.time≤b.time))
    (nn : ∀ e∈s.history,0≤e.time) (old : ∀ e∈s.history,Timed M order b e)
    {q : Bundle V C} (take : next M T blocked b s=some q) : Timed M order b q.source := by
  classical
  obtain ⟨slow,_,_,_,_,charge,_,size⟩ := scheduled_properties M T blocked b s take
  obtain ⟨z,born,time⟩ := actual_times M T blocked b s take
  let u := q.source.vertex
  by_cases seed : u∈M.seed
  · change u ∈ M.seed at seed
    change birth M.seed M.threshold b s.history u=some z at born
    have zero : z=0 := by simpa only [birth,if_pos seed,Option.some.injEq] using born.symm
    refine ⟨∅,by simp,by simp,fun y _ => ?_⟩
    rw [time,zero,zero_add]
    exact slow_seed_due M g order unique fixed y u slow seed
  · let Q := parents M.threshold b s.history u
    let P := labels Q
    have distinct := parents_distinct M.threshold b s.history u uniq
    have qc : P.card=M.threshold u := by
      change ((parents M.threshold b s.history u).map Event.vertex).toFinset.card=M.threshold u
      rw [List.toFinset_card_of_nodup distinct,List.length_map,size seed]
    have times := parent_not_later M b s.history u seed born chron
    have each (v : V) (hv : v∈P) : ∃ W : Finset (Sym2 V),
        (∀ i∈W,b i=true) ∧ W.card≤scoreAt Q v ∧ b s(u,v)=true ∧
        (∀ y : Edges V,(∀ i∈W,y i=true) → ServedBy M order y z v) ∧ 0≤z := by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      have member := parent_prefix (H:=s.history) (P:=s.history) List.prefix_rfl ha
      obtain ⟨W,on,paid,realize⟩ := old a member.1
      exact ⟨W,on,paid.trans (scoreAt_mem ha),member.2,fun y hy =>
        servedBy_mono M order y (times a ha) (realize y hy),(nn a member.1).trans (times a ha)⟩
    let W (v : V) := if hv : v∈P then (each v hv).choose else ∅
    have spec (v) (hv : v∈P) : (∀ i∈W v,b i=true) ∧ (W v).card≤scoreAt Q v ∧ b s(u,v)=true ∧
        (∀ y : Edges V,(∀ i∈W v,y i=true) → ServedBy M order y z v) ∧ 0≤z := by
      simpa [W,hv] using (each v hv).choose_spec
    obtain ⟨v,hv⟩ := card_pos.mp (show 0<P.card from qc ▸ positive u slow)
    refine ⟨completingEdges u P W,?_,?_,?_⟩
    · intro i hi
      obtain ⟨v,hv,hz⟩ := mem_biUnion.mp hi
      rcases mem_insert.mp hz with rfl | prev
      · exact (spec v hv).2.2.1
      · exact (spec v hv).1 _ prev
    · calc
        _ ≤ P.card+∑ v ∈ P,(W v).card := completingEdges_card _ _ _
        _ ≤ P.card+∑ v ∈ P,scoreAt Q v := Nat.add_le_add_left (sum_le_sum (fun w hw => (spec w hw).2.1)) _
        _ = _ := by rw [charge,score,if_neg seed,qc,scoreAt_sum]
    · intro y on
      rw [time]
      apply slow_parents_due M g order unique fixed delay y u slow seed (positive u slow) P qc.ge z (spec v hv).2.2.2.2
      intro w hw
      exact ⟨(spec w hw).2.2.2.1 y (fun i hi => on i (mem_biUnion.mpr ⟨w,hw,mem_insert_of_mem hi⟩)),
        on _ (mem_biUnion.mpr ⟨w,hw,mem_insert_self _ _⟩)⟩

end GTAll.Service
