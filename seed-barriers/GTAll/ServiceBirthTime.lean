import GTAll.ServiceCapReplay

namespace GTAll.Service

open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

omit [Fintype V] [LinearOrder V] in
/-- Appending marks after the threshold-completing parent preserves the
    entire ordered parent list and its scheduled absolute birth time. -/
theorem parents_after_birth (r : V → ℕ) (b : Edges V) (H Δ : List (Event V)) (u : V)
    (full : (parents r b H u).length=r u) :
    parents r b (H++Δ) u=parents r b H u := by
  have h : r u ≤ (H.filter fun e => b s(u,e.vertex)).length := by
    simp only [parents,List.length_take] at full
    omega
  simp [parents,List.take_append_of_le_length h]

omit [Fintype V] in
theorem persist_birth (S : Finset V) (r : V → ℕ) (b : Edges V) (H Δ : List (Event V))
    (u : V) {t : ℝ} (born : birth S r b H u=some t) : birth S r b (H++Δ) u=some t := by
  by_cases seed : u∈S
  · simpa [birth,seed] using born
  · have full : (parents r b H u).length=r u := by
      by_contra no
      simp [birth,seed,no] at born
    simpa [birth,parents_after_birth r b H Δ u full] using born

omit [Fintype V] in
/-- In an instantaneous bundle, every newly completed birth has the exact
    bundle time. Previously completed births retain their original time. -/
theorem newly_born_at_bundle (S : Finset V) (r : V → ℕ) (b : Edges V) (H Δ : List (Event V))
    (u : V) (t t' : ℝ) (common : ∀ e ∈ Δ,e.time=t)
    (before : birth S r b H u=none) (after : birth S r b (H++Δ) u=some t') :
    t'=t := by
  classical
  by_cases seed : u∈S
  · simp [birth,seed] at before
  let A := H.filter (fun e => b s(u,e.vertex))
  let B := Δ.filter (fun e => b s(u,e.vertex))
  have eq : parents r b (H++Δ) u = A.take (r u) ++ B.take (r u-A.length) := by
    simp [parents,A,B,List.take_append_eq_append_take]
  have sfx : B.take (r u-A.length) ≠ [] := by
    intro empty
    have same : parents r b (H++Δ) u=parents r b H u := by rw [eq,empty,List.append_nil]; rfl
    have impossible : birth S r b (H++Δ) u=birth S r b H u := by simp [birth,same]
    rw [impossible,before] at after
    contradiction
  let last := (B.take (r u-A.length)).getLast sfx
  have inside : last ∈ Δ := (List.mem_filter.mp (List.mem_of_mem_take (List.getLast_mem sfx))).1
  have lastTime := common last inside
  have full : (parents r b (H++Δ) u).length=r u := by
    have decoded := after
    simp [birth,seed] at decoded
    exact decoded.1
  rw [birth,if_neg seed,if_pos full,eq,List.getLast?_append_of_ne_nil _ sfx,
    List.getLast?_eq_getLast_of_ne_nil sfx] at after
  exact (Option.some.inj after).symm.trans lastTime

omit [Fintype V] [DecidableEq C] in
theorem one_bundle_time (M : Model V C) (q : Bundle V C) :
    ∀ e ∈ q.source :: expand M.walk q.source.time q.source.score q.hits,e.time=q.source.time := by
  intro e he
  rcases List.mem_cons.mp he with rfl | tail
  · rfl
  obtain ⟨a,_,hv⟩ := List.mem_flatMap.mp tail
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hv
  rfl

/-- A calendar slot's first coordinate is its actual service time and
    its second coordinate fixes the vertex. -/
theorem calendar_slot_iff (L S T : Finset V) (r : V → ℕ) (d : V → ℝ) (b : Edges V)
    (H : List (Event V)) (w : Slot V) :
    w∈calendar L S T r d b H ↔
      let u := (ofLex w).2
      u ∈ L ∧ u ∉ T ∧ u ∉ H.map Event.vertex ∧
      ∃ t,birth S r b H u=some t ∧ (ofLex w).1=t+d u := by
  constructor
  · intro hw
    obtain ⟨u,_,prop⟩ := mem_biUnion.mp hw
    unfold proposal at prop
    split at prop
    · rename_i ok
      cases z : birth S r b H u with
      | none => simp [z] at prop
      | some t =>
        simp [z] at prop
        subst w
        exact ⟨ok.1,ok.2.1,ok.2.2,t,z,rfl⟩
    · simp at prop
  · rintro ⟨slow,alive,fresh,t,born,time⟩
    refine mem_biUnion.mpr ⟨(ofLex w).2,mem_univ _,?_⟩
    simp [proposal,slow,alive,fresh,born,←time]

theorem scheduled_le_all (M : Model V C) (T : Finset V) (blocked : Finset C) (b : Edges V)
    (s : State V C) {q : Bundle V C} (chosen : next M T blocked b s=some q) :
    let cal := calendar M.slow M.seed T M.threshold M.delay b s.history
    toLex (q.source.time,q.source.vertex)∈cal ∧ ∀ w∈cal,q.source.time≤(ofLex w).1 := by
  unfold next at chosen
  cases win : winner M T b s with
  | none => simp [win] at chosen
  | some w =>
    simp [win] at chosen
    subst q
    unfold winner at win
    split at win
    · rcases (Option.filter_eq_some.mp win) with ⟨hw,_⟩
      unfold first at hw
      split at hw
      · rename_i hn
        have min := Option.some.inj hw
        subst w
        exact ⟨min'_mem _ hn,fun v hv => (Prod.Lex.toLex_le_toLex'.mp (min'_le _ v hv)).1⟩
      · contradiction
    · contradiction

end GTAll.Service
