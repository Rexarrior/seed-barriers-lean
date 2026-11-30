import GTAll.DeadlinePhysicalHybrid

namespace GTAll.Service
open Finset GTAll.Quenched
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

private theorem short_trace_stops (M : Model V C) (b : Edges V) (f : ℕ) (s : State V C)
    (short : (bundles M ∅ ∅ b f s).length<f) :
    next M ∅ ∅ b ((bundles M ∅ ∅ b f s).foldl (appendBundle M) s)=none := by
  induction f generalizing s with
  | zero => omega
  | succ f ih =>
    cases step : next M ∅ ∅ b s with
    | none => simp [bundles,step]
    | some q =>
      simp only [bundles,step,List.length_cons,Nat.add_lt_add_iff_right] at short
      simpa only [bundles,step,List.foldl_cons] using ih _ short

private theorem nonempty_calendar_moves (M : Model V C) (b : Edges V) (s : State V C)
    (nod : M.deadline=none) (limits : s.history.length≤M.massCap ∧ s.services<M.serviceCap)
    (nonempty : 0<(waitingSet M ∅ b s).card) : (next M ∅ ∅ b s).isSome=true := by
  obtain ⟨v,hv⟩ := card_pos.mp nonempty
  obtain ⟨slow,alive,fresh,ready⟩ := mem_filter.mp hv
  obtain ⟨t,born⟩ := Option.isSome_iff_exists.mp ready
  let W := calendar M.slow M.seed ∅ M.threshold M.delay b s.history
  have inside : toLex (t+M.delay v,v)∈W :=
    (calendar_slot_iff _ _ _ _ _ _ _ _).mpr ⟨slow,alive,fresh,t,born,rfl⟩
  have nen : W.Nonempty := ⟨_,inside⟩
  simp [next,winner,limits,first,show (calendar M.slow M.seed ∅ M.threshold M.delay b s.history).Nonempty from nen,nod,Option.filter]

/-- Positivity of the completed hybrid through every rank before u forces
the original process to reach u. The resource tests have their unbounded
original-graph values before applying the smaller observer window at τ. -/
theorem original_reaches_positive_ranks (M : Model V C) (g : Geometry M) (b : Edges V)
    (u : ℕ) (s : State V C) (valid : Valid M s) (zero : s.services=0) (nod : M.deadline=none)
    (mass : Fintype.card V≤M.massCap) (fuel : u≤M.serviceCap) (Q : ℕ → ℤ)
    (actual : ∀ k≤u,let qs := bundles M ∅ ∅ b k s
      Q qs.length=((waitingSet M ∅ b (qs.foldl (appendBundle M) s)).card:ℤ))
    (positive : ∀ h<u,0<Q h) : (bundles M ∅ ∅ b u s).length=u := by
  let qs := bundles M ∅ ∅ b u s
  let endState := qs.foldl (appendBundle M) s
  by_contra ne
  have short : qs.length<u := lt_of_le_of_ne (bundles_length M ∅ ∅ b u s) ne
  have rank : endState.services=qs.length := by simp [endState,final_service_count,zero]
  have limit : endState.history.length≤M.massCap := by
    have ok := (valid_prefix M g ∅ ∅ b u s valid qs List.prefix_rfl).unique.length_le_card
    exact (show endState.history.length≤Fintype.card V by simpa [endState] using ok).trans mass
  have waiting : 0<(waitingSet M ∅ b endState).card := by
    have yes := positive qs.length short
    have id : Q qs.length=((waitingSet M ∅ b endState).card:ℤ) := actual u le_rfl
    omega
  have move := nonempty_calendar_moves M b endState nod ⟨limit,rank.trans_lt (short.trans_le fuel)⟩ waiting
  have stop := short_trace_stops M b u s short
  change next M ∅ ∅ b endState=none at stop
  rw [stop] at move; contradiction

end GTAll.Service
