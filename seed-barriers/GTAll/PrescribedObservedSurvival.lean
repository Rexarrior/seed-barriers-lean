import GTAll.PhysicalHistoryFamily
import GTAll.HaltTime

namespace GTAll.ClockQueue
open Finset MeasureTheory GTAll.Clocks GTAll.Pairing
variable {E V : Type*} [DecidableEq E] [Fintype V] [DecidableEq V]

/-- A test on only the observed chronological partner prefix. It fails as soon
as the available active ends are exhausted, including exactly at the horizon. -/
def activeAfterObserved (owner : E → V) (R : V → ℕ) (seed : Finset V) :
    Finset E → Finset E → List (E × E) → Prop
  | s,b,[] => ∃ e∈s,owner e∈active owner R seed b
  | s,b,(r,w)::xs => (∃ e∈s,owner e∈active owner R seed b) ∧
      activeAfterObserved owner R seed ((s.erase r).erase w) (insert w b) xs

private theorem observed_empty_of_halted (owner : E → V) (R : V → ℕ) (seed : Finset V)
    {s b : Finset E} (stop : ∀ e∈s,owner e∉active owner R seed b) (l : List (E × E)) :
    ¬activeAfterObserved owner R seed s b l := by
  have no : ¬∃ e∈s,owner e∈active owner R seed b := fun ⟨e,he,live⟩ => stop e he live
  cases l with
  | nil => exact no
  | cons q xs => cases q; exact fun h => no h.1

/-- Any completion after physical extinction gives exactly the same survival
decision from the observed prefix. The proof covers a ring at time h. -/
theorem observed_journey_survival [Fintype E] (owner : E → V) (R : V → ℕ) (seed : Finset V) (time : E → ℝ)
    (pos : ∀ e,0<time e) (inj : Function.Injective time) {u s b τ t c p}
    (path : Journey owner R seed time u s b τ t c p) (tr : ClockTrace owner R seed time u s b)
    (h : ℝ) (past : u≤h) (extra : List (E × E)) :
    activeAfterObserved owner R seed s b ((p++extra).takeWhile (fun e => decide (time e.2≤h))) ↔ h<τ := by
  induction path with
  | stop stop =>
    exact iff_of_false (observed_empty_of_halted owner R seed stop _) (not_lt_of_ge past)
  | @ring u s b r w τ t c p hr live hw first tail ih =>
    have next := ClockTrace.ring tr hr live hw first
    have available : ∃ e∈s,owner e∈active owner R seed b := ⟨r,hr,live⟩
    by_cases done : time w≤h
    · simpa only [List.cons_append,List.takeWhile_cons,decide_eq_true done,ite_true,
        activeAfterObserved,available,true_and] using (ih next done)
    · have future := (lt_of_not_ge done).trans_le (journey_times owner R seed time pos inj tail next).1
      simp [List.takeWhile_cons,done,activeAfterObserved,available,future]

/-- The actual halt time on the raw independent stub clocks is observable
from the time-truncated prefix of the completed pairing. -/
theorem physical_survival_observable {k : ℕ} [Nonempty (Fin (endCount k))]
    (owner : Fin (endCount k) → V) (R : V → ℕ) (seed : Finset V) (h : ℝ) (hn : 0≤h) :
    ∀ᵐ w ∂clockProduct (endCount k),
      activeAfterObserved owner R seed univ ∅ ((allPairs owner R seed k w).takeWhile (fun e => decide (w e.2≤h))) ↔
        h<haltTime owner R seed k w := by
  filter_upwards [stopped_exploration owner R seed k (endCount_eq k),clocks_positive (endCount k),
    clocks_injective (endCount k)] with w run pos inj
  obtain ⟨τ,t,c,p,path,pref,pair,rest⟩ := run
  obtain ⟨extra,eq⟩ := pref
  have full : p++extra=allPairs owner R seed k w := eq
  have clock : haltTime owner R seed k w=τ := by
    unfold haltTime
    rw [←pair,journey_finish path]
  rw [←full,clock]
  exact observed_journey_survival owner R seed w pos inj path .start h hn extra
end GTAll.ClockQueue
