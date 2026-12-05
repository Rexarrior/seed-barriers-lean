import GTAll.ThresholdTiming
import GTAll.DeadlinePrefix

namespace GTAll.Service

open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- Full, undeleted physical history through a specified finite deadline. -/
noncomputable def fullHistory (M : Model V C) (order : List (C × V)) (b : Edges V) (t : ℝ) :=
  let N := Fintype.card V
  let s := initial order ∅
  ((bundles (through (withCaps M N (N+1)) t) ∅ ∅ b (N+1) s).foldl (appendBundle M) s).history

def ServedBy (M : Model V C) (order : List (C × V)) (b : Edges V) (t : ℝ) (u : V) : Prop :=
  u∈labels (fullHistory M order b t)

theorem full_by_time (M : Model V C) (order : List (C × V)) (b : Edges V) (t : ℝ) (time : 0≤t) :
    ∀ e∈fullHistory M order b t,e.time≤t := by
  apply full_history_by_deadline (withCaps M (Fintype.card V) (Fintype.card V+1)) ∅ ∅ b (Fintype.card V+1) (initial order ∅) t
  intro e he
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
  exact time

theorem deadline_mono (M : Model V C) (order : List (C × V)) (b : Edges V) {t t' : ℝ}
    (ht : t≤t') : fullHistory M order b t <+: fullHistory M order b t' :=
  deadline_history_prefix (withCaps M (Fintype.card V) (Fintype.card V+1)) ∅ ∅ b (Fintype.card V+1) (initial order ∅) ht

theorem servedBy_mono (M : Model V C) (order : List (C × V)) (b : Edges V) {t t' : ℝ}
    (ht : t≤t') {u : V} (hu : ServedBy M order b t u) : ServedBy M order b t' u := by
  obtain ⟨e,he,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,(deadline_mono M order b ht).sublist.subset he,eq⟩)

/-- Time-zero ordinary initializations are included at every nonnegative
    deadline, also when the entire physical process has no later services. -/
theorem timeZero_served (M : Model V C) (order : List (C × V)) (b : Edges V)
    (t : ℝ) {c : C} {u : V} (h : (c,u)∈order) : ServedBy M order b t u := by
  let s := initial order (∅ : Finset C)
  let Q := bundles (through (withCaps M (Fintype.card V) (Fintype.card V+1)) t) ∅ ∅ b (Fintype.card V+1) s
  have old : (⟨u,0,0⟩:Event V)∈s.history := by
    apply List.mem_map.mpr
    exact ⟨(c,u),List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩
  have member := (history_grows M s Q).sublist.subset old
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,member,rfl⟩)

/-- The physical full simulator leaves no eligible absent nonordinary
    vertex whose threshold birth plus fixed delay meets the deadline. -/
theorem born_due_served (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ v∈order,M.component v.2=some v.1)
    (b : Edges V) (t : ℝ) (u : V) (slow : u∈M.slow) {z : ℝ}
    (born : birth M.seed M.threshold b (fullHistory M order b t) u=some z)
    (due : z+M.delay u≤t) : ServedBy M order b t u := by
  let N := Fintype.card V
  let A := through (withCaps M N (N+1)) t
  have ga : Geometry A := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  have good := initial_valid M order ∅ unique fixed
  have va : Valid A (initial order ∅) := ⟨good.unique,good.seen⟩
  have stopped := no_due_after_full A ga ∅ ∅ b (initial order ∅) va (Nat.zero_le _) (le_refl N)
    (Nat.lt_succ_self N) t rfl
  by_contra no
  have fresh : u ∉ (fullHistory M order b t).map Event.vertex := fun hx => no (List.mem_toFinset.mpr hx)
  let w : Slot V := toLex (z+M.delay u,u)
  have slot : w∈calendar M.slow M.seed ∅ M.threshold M.delay b (fullHistory M order b t) :=
    (calendar_slot_iff _ _ _ _ _ _ _ _).mpr ⟨slow,by simp,fresh,z,born,rfl⟩
  exact not_lt_of_ge due (stopped w slot)

/-- A nonordinary seed serves by the instant its own delay expires, even when
    other services have identical scheduled times. -/
theorem slow_seed_due (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ v∈order,M.component v.2=some v.1)
    (b : Edges V) (u : V) (slow : u∈M.slow) (seed : u∈M.seed) :
    ServedBy M order b (M.delay u) u :=
  born_due_served M g order unique fixed b _ u slow (z:=0) (by simp [birth,seed]) (by simp)

end GTAll.Service
