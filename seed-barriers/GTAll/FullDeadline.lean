import GTAll.ServiceChronology
import GTAll.ServiceEntryBound

namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

omit [Fintype V] in
theorem bundled_mass_grows (M : Model V C) (s : State V C) (qs : List (Bundle V C)) :
    s.history.length+qs.length ≤ (qs.foldl (appendBundle M) s).history.length := by
  induction qs generalizing s with
  | nil => simp
  | cons q qs ih =>
    have b := ih (appendBundle M s q)
    simp only [List.foldl_cons,List.length_cons,appendBundle,List.length_append] at b ⊢
    omega

theorem short_trace_stopped (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (f : ℕ) (s : State V C) (short : (bundles M T blocked b f s).length<f) :
    next M T blocked b ((bundles M T blocked b f s).foldl (appendBundle M) s)=none := by
  induction f generalizing s with
  | zero => omega
  | succ f ih =>
    cases h : next M T blocked b s with
    | none => simp [bundles,h]
    | some q =>
      simp only [bundles,h,List.foldl_cons] at short ⊢
      exact ih _ (by simpa using short)

/-- With caps large enough for every vertex, fuel equal to n+1 leaves the
    physical process at a genuinely stopped state. Repeated vertices cannot
    consume fuel. Both implementation caps still permit another decision. -/
theorem full_stopped (M : Model V C) (g : Geometry M) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (s : State V C) (valid : Valid M s) (init : s.services≤s.history.length)
    (mass : Fintype.card V≤M.massCap) (services : Fintype.card V<M.serviceCap) :
    let endState := (bundles M T blocked b (Fintype.card V+1) s).foldl (appendBundle M) s
    endState.history.length≤M.massCap ∧ endState.services<M.serviceCap ∧ next M T blocked b endState=none := by
  let qs := bundles M T blocked b (Fintype.card V+1) s
  let endState := qs.foldl (appendBundle M) s
  have v := valid_prefix M g T blocked b _ s valid qs List.prefix_rfl
  have size : endState.history.length≤Fintype.card V := by
    have h := card_le_univ (labels endState.history)
    have nd : (endState.history.map Event.vertex).Nodup := v.unique
    simpa only [labels,List.toFinset_card_of_nodup nd,List.length_map] using h
  have growth := bundled_mass_grows M s qs
  change s.history.length+qs.length≤endState.history.length at growth
  have count := final_service_count M s qs
  change endState.services=s.services+qs.length at count
  change endState.history.length≤M.massCap ∧ endState.services<M.serviceCap ∧ _
  exact ⟨size.trans mass,by omega,short_trace_stopped M T blocked b _ s (by change qs.length<_; omega)⟩

/-- No pending calendar slot with time at most the deadline survives the
    completed full run. This includes births activated in the final bundle. -/
theorem no_due_after_full (M : Model V C) (g : Geometry M) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (s : State V C) (valid : Valid M s) (init : s.services≤s.history.length)
    (mass : Fintype.card V≤M.massCap) (services : Fintype.card V<M.serviceCap)
    (τ : ℝ) (deadline : M.deadline=some τ) :
    let endState := (bundles M T blocked b (Fintype.card V+1) s).foldl (appendBundle M) s
    ∀ w∈calendar M.slow M.seed T M.threshold M.delay b endState.history,τ<(ofLex w).1 := by
  let endState := (bundles M T blocked b (Fintype.card V+1) s).foldl (appendBundle M) s
  let cal := calendar M.slow M.seed T M.threshold M.delay b endState.history
  obtain ⟨a,d,stop⟩ := full_stopped M g T blocked b s valid init mass services
  change ∀ w∈cal,τ<(ofLex w).1
  intro w hw
  by_contra h
  have wn : (ofLex w).1≤τ := le_of_not_gt h
  have ne : cal.Nonempty := ⟨w,hw⟩
  have minle : (ofLex (cal.min' ne)).1≤(ofLex w).1 :=
    (Prod.Lex.toLex_le_toLex'.mp (cal.min'_le w hw)).1
  have win : winner M T b endState=some (cal.min' ne) := by
    unfold winner
    rw [if_pos ⟨a,d⟩]
    change ((first cal).filter _) = some (cal.min' ne)
    rw [first,dif_pos ne]
    simp [deadline,Option.filter,minle.trans wn]
  change next M T blocked b endState=none at stop
  simp [next,win] at stop

end GTAll.Service
