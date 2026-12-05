import GTAll.HaltTime

namespace GTAll.ClockQueue

open Finset GTAll.Pairing GTAll.Clocks MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem active_initial {E : Type*} (owner : E → V) (R : V → ℕ) (seed : Finset V)
    (positive : ∀ i,0<R i) : active owner R seed ∅=seed := by
  ext i
  simp [active,row,(positive i).ne']

/-- The matching law proven directly on the physical clock space applies to
    the same threshold-driven reservation rule used in the stopped queue. -/
theorem bootstrap_pairing_probability {n : ℕ} [Nonempty (Fin n)] (owner : Fin n → V)
    (R : V → ℕ) (seed : Finset V) (k : ℕ) (even : n=2*k)
    (f : Fin n → Fin n) (mate : Mate univ f) :
    (Measure.pi (fun _ : Fin n => lifetime)).real
        {time | ∀ e∈schedule (reserveEnd owner R seed) (addMark owner R seed) k ∅
          (priorityList (Tuple.sort time)),f e.1=e.2}=(Nat.doubleFactorial (2*k):ℝ)/n.factorial :=
  physical_pairing_probability _ _ (reserve_valid owner R seed) k ∅ f even mate

theorem journey_nonempty {E : Type*} [DecidableEq E] {owner : E → V} {R : V → ℕ} {seed : Finset V}
    {time : E → ℝ} {u s b τ t c p} (path : Journey owner R seed time u s b τ t c p)
    (live : ∃ e∈s,owner e∈active owner R seed b) : p≠[] := by
  cases path with
  | stop h => obtain ⟨e,he,ha⟩ := live; exact (h e he ha).elim
  | ring => simp

/-- The signed stopped queue uses the measurable time obtained by running the
    actual finite reservation algorithm. Its terminal active set agrees with
    the bootstrap closure for every simple completion of this very run. -/
theorem physical_queue {n : ℕ} [Nonempty (Fin n)] (owner : Fin n → V) (R : V → ℕ) (seed : Finset V)
    (k : ℕ) (even : n=2*k) (incident : ∃ e,owner e∈seed) :
    ∀ᵐ time ∂Measure.pi (fun _ : Fin n => lifetime),
      let p := activePrefix owner R seed k ∅ (priorityList (Tuple.sort time))
      let τ := haltTime owner R seed k time
      let W := fun v => (n:ℤ)-1-2*(ringsBy time p v:ℤ)
      let Q := fun v => W v-(inactive owner R seed (expiredSet time v):ℤ)
      W 0=(n:ℤ)-1 ∧ 0<τ ∧ (∀ v,0≤v → v<τ → 0≤Q v) ∧ Q τ= -1 ∧
        ∃ s b,Journey owner R seed time 0 univ ∅ τ s b p ∧
        ∀ (f : Fin n → Fin n) (mate : Mate univ f) (simple : SimpleEnds owner f)
          [DecidableRel (matchGraph owner f mate simple).Adj],
          (∀ e∈schedule (reserveEnd owner R seed) (addMark owner R seed) k ∅ (priorityList (Tuple.sort time)),
              f e.1=e.2) → active owner R seed b=GTAll.closure (matchGraph owner f mate simple) R seed := by
  filter_upwards [stopped_exploration owner R seed k even,clocks_positive n,clocks_injective n] with time result pos inj
  obtain ⟨τ,s,b,p,path,_,pEq,start,wait,final,closed⟩ := result
  have hτ : haltTime owner R seed k time=τ := by
    unfold haltTime
    rw [←pEq]; exact journey_finish path
  have tauPos : 0<τ := by
    have info := journey_times owner R seed time pos inj path ClockTrace.start
    obtain ⟨e,he⟩ := incident
    have live := journey_nonempty path ⟨e,mem_univ e,mem_union_left _ he⟩
    obtain ⟨edge,hin⟩ := List.exists_mem_of_ne_nil p live
    exact (info.2.1 _ hin).1.trans_le (info.2.1 _ hin).2
  dsimp only
  rw [←pEq,hτ,start]
  exact ⟨by simp,tauPos,wait,final,⟨s,b,path,closed⟩⟩

end GTAll.ClockQueue
