import GTAll.EnergyContact
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Option

namespace GTAll.Service

open Finset GTAll.Revealment
variable {V : Type*} [Fintype V] [LinearOrder V]

structure Event (V : Type*) where
  vertex : V
  time : ℝ
  score : ℕ

abbrev Edges (V : Type*) := Bits (Sym2 V)

noncomputable def incident (D : Finset V) : Finset (Sym2 V) :=
  univ.filter fun e => ∃ v ∈ D,v ∈ e

theorem surviving_edge (D : Finset V) (b : Edges V) {u v : V}
    (hu : u ∉ D) (hv : v ∉ D) :
    GTAll.Energy.exterior (incident D) b s(u,v) = b s(u,v) := by
  classical
  have h : s(u,v) ∉ incident D := by
    intro mem
    obtain ⟨x,hx,pair⟩ := (mem_filter.mp mem).2
    rcases Sym2.mem_iff.mp pair with rfl | rfl
    · exact hu hx
    · exact hv hx
  exact if_neg h

/-- Parent marks are read in chronological service order, also inside one
    instantaneous component traversal. The actual history serves a label once. -/
def parents (r : V → ℕ) (b : Edges V) (H : List (Event V)) (u : V) :=
  (H.filter (fun v => b s(u,v.vertex))).take (r u)

def score (S : Finset V) (r : V → ℕ) (b : Edges V) (H : List (Event V)) (u : V) :=
  if u ∈ S then 0 else r u + ((parents r b H u).map Event.score).sum

/-- A seed has birth time zero. The birth time of a nonseed is the time on its
    threshold-completing parent. Nonordinary thresholds are positive. -/
noncomputable def birth (S : Finset V) (r : V → ℕ) (b : Edges V)
    (H : List (Event V)) (u : V) : Option ℝ :=
  if u ∈ S then some 0 else
    let P := parents r b H u
    if P.length = r u then P.getLast?.map Event.time else none

abbrev Slot (V : Type*) := ℝ ×ₗ V

/-- The service calendar uses absolute service times and fixed label tie order.
    Ordinary components are completed inside the winner's bundle. -/
noncomputable def proposal (L S T : Finset V) (r : V → ℕ) (delay : V → ℝ)
    (b : Edges V) (H : List (Event V)) (u : V) : Option (Slot V) :=
  if u ∈ L ∧ u ∉ T ∧ u ∉ H.map Event.vertex then
    (birth S r b H u).map fun t => toLex (t + delay u,u)
  else none

noncomputable def calendar (L S T : Finset V) (r : V → ℕ) (delay : V → ℝ)
    (b : Edges V) (H : List (Event V)) : Finset (Slot V) :=
  univ.biUnion (fun u => (proposal L S T r delay b H u).toFinset)

noncomputable def first {δ : Type*} [LinearOrder δ] (s : Finset δ) : Option δ :=
  if h : s.Nonempty then some (s.min' h) else none

theorem first_restrict {δ : Type*} [LinearOrder δ] {s t : Finset δ} {a : δ}
    (h : first s = some a) (sub : t ⊆ s) (ha : a ∈ t) : first t = some a := by
  have ht : t.Nonempty := ⟨a,ha⟩
  have hs : s.Nonempty := ht.mono sub
  simp only [first,dif_pos hs,Option.some.injEq] at h
  simp only [first,dif_pos ht,Option.some.injEq]
  apply le_antisymm (min'_le t a ha)
  exact h.ge.trans (min'_le s _ (sub (min'_mem _ _)))

theorem deleted_parent_list (D : Finset V) (r : V → ℕ) (b : Edges V)
    (H : List (Event V)) (hH : ∀ e ∈ H,e.vertex ∉ D) {u : V} (hu : u ∉ D) :
    parents r (GTAll.Energy.exterior (incident D) b) H u = parents r b H u := by
  unfold parents
  congr 1
  exact List.filter_congr (fun e he => surviving_edge D b hu (hH e he))

theorem deleted_score (D S : Finset V) (r : V → ℕ) (b : Edges V)
    (H : List (Event V)) (hH : ∀ e ∈ H,e.vertex ∉ D) {u : V} (hu : u ∉ D) :
    score S r (GTAll.Energy.exterior (incident D) b) H u = score S r b H u := by
  simp [score,deleted_parent_list D r b H hH hu]

omit [Fintype V] in
private theorem proposal_label {L S T : Finset V} {r : V → ℕ} {delay : V → ℝ}
    {b : Edges V} {H : List (Event V)} {u : V} {w : Slot V}
    (h : w ∈ (proposal L S T r delay b H u).toFinset) : (ofLex w).2 = u := by
  unfold proposal at h
  split at h
  · cases e : birth S r b H u with
    | none => simp [e] at h
    | some t =>
      simp [e] at h
      subst w
      rfl
  · simp at h

/-- Deleting vertices which have sent no marks erases exactly their own
    pending services from the physical calendar. This includes already born
    nonseeds whose positive service delays have not yet elapsed. -/
theorem deleted_calendar (D L S T : Finset V) (r : V → ℕ) (delay : V → ℝ)
    (b : Edges V) (H : List (Event V)) (hH : ∀ e ∈ H,e.vertex ∉ D) :
    calendar L S (T ∪ D) r delay (GTAll.Energy.exterior (incident D) b) H =
      (calendar L S T r delay b H).filter (fun w => (ofLex w).2 ∉ D) := by
  classical
  have same (u : V) (hu : u ∉ D) :
      proposal L S (T ∪ D) r delay (GTAll.Energy.exterior (incident D) b) H u =
      proposal L S T r delay b H u := by
    simp [proposal,birth,hu,deleted_parent_list D r b H hH hu]
  ext w
  simp only [calendar,mem_biUnion,mem_univ,true_and,mem_filter]
  constructor
  · rintro ⟨u,hu⟩
    by_cases hd : u ∈ D
    · simp [proposal,hd] at hu
    · rw [same _ hd] at hu
      exact ⟨⟨u,hu⟩,by simpa only [proposal_label hu] using hd⟩
  · rintro ⟨⟨u,hu⟩,hd⟩
    have hD : u ∉ D := by simpa only [proposal_label hu] using hd
    exact ⟨u,by rw [same _ hD]; exact hu⟩

theorem deleted_winner (D L S T : Finset V) (r : V → ℕ) (delay : V → ℝ)
    (b : Edges V) (H : List (Event V)) (hH : ∀ e ∈ H,e.vertex ∉ D)
    {w : Slot V} (next : first (calendar L S T r delay b H) = some w)
    (hw : (ofLex w).2 ∉ D) :
    first (calendar L S (T ∪ D) r delay (GTAll.Energy.exterior (incident D) b) H) = some w := by
  rw [deleted_calendar D L S T r delay b H hH]
  apply first_restrict next (filter_subset _ _)
  apply mem_filter.mpr
  refine ⟨?_,hw⟩
  unfold first at next
  split at next
  · rename_i hn
    exact Option.some.inj next ▸ min'_mem _ hn
  · contradiction

end GTAll.Service
