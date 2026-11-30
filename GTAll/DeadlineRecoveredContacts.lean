import GTAll.DeadlineRecoveredWinner
import GTAll.DeadlinePhysicalComponentTape

namespace GTAll.Service
open Finset GTAll.Quenched
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- Read a completed U row by its original ordinary label. -/
def completedUValue (rows : List (V → Bool)) (after : ℕ → V → Bool) (i : ℕ) (v : V) :=
  (rows[i]?.getD (after i)) v

/-- Equality of the indexed component U-tapes implies equality of every
ordinary-label reading below the original outside-rank horizon. -/
theorem completed_component_readings (M : Model V C) (f : ℕ) (A B : List (V → Bool))
    (post post' : ℕ → V → Bool)
    (same : ∀ c,physicalUTape M f A (fun i => post i.val) c=physicalUTape M f B (fun i => post' i.val) c)
    (i : ℕ) (inside : i<f) (v : V) (c : C) (member : M.component v=some c) :
    completedUValue A post i v=completedUValue B post' i v := by
  have vm : v∈members M c := mem_filter.mpr ⟨mem_univ _,member⟩
  have range : v∈Set.range ((members M c).orderEmbOfFin rfl) := by rwa [range_orderEmbOfFin]
  obtain ⟨j,rfl⟩ := range
  exact congrFun (same c) ((⟨i,inside⟩ : Fin f),j)

/-- For two actual entries with the same winner, a common completed original
U row forces precisely the same list of first contacts and traversal roots. -/
theorem contacts_from_physical_column (M : Model V C) (b b' : Edges V) (pad pad' : ℕ → V → Bool)
    (s t : State V C) (q q' : Bundle V C) (source : q.source.vertex=q'.source.vertex)
    (seen : s.seen=t.seen) (first : next M ∅ ∅ b s=some q) (second : next M ∅ ∅ b' t=some q')
    (bits : ∀ v c,M.component v=some c →
      physicalUColumn M b pad s q v=physicalUColumn M b' pad' t q' v) : q.hits=q'.hits := by
  have left := (scheduled_properties M ∅ ∅ b s first).2.2.2.2.2.2.1
  have right := (scheduled_properties M ∅ ∅ b' t second).2.2.2.2.2.2.1
  rw [left,right,source,seen]
  apply contacts_from_unseen
  intro v _ c member fresh _
  have eq := bits v c member
  simpa [physicalUColumn,member,seen,source,fresh] using eq

/-- The score-free information carried between consecutive service checkpoints. -/
def sameServicePrefix (s t : State V C) : Prop :=
  s.history.map Event.vertex=t.history.map Event.vertex ∧
  s.history.map Event.time=t.history.map Event.time ∧ s.seen=t.seen ∧ s.services=t.services

omit [Fintype V] in
/-- Equal service label, date and ordered first contacts extend the full synchronized
history, including all individual ordinary vertices in the instantaneous bundle. -/
theorem append_same_service_prefix (M : Model V C) (s t : State V C) (q q' : Bundle V C)
    (before : sameServicePrefix s t) (vertex : q.source.vertex=q'.source.vertex)
    (date : q.source.time=q'.source.time) (hits : q.hits=q'.hits) :
    sameServicePrefix (appendBundle M s q) (appendBundle M t q') := by
  obtain ⟨labels,dates,seen,ranks⟩ := before
  simp [sameServicePrefix,appendBundle,expand,List.map_flatMap,List.map_map,Function.comp_def,
    labels,dates,seen,ranks,vertex,date,hits]

end GTAll.Service
