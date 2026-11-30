import GTAll.DeadlineRecoveredPrefix
import GTAll.DeadlineGraphPolicy

namespace GTAll.Service
open Finset GTAll.Quenched
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

omit [DecidableEq C] in
/-- The full scientific J rows of slow nonseeds determine the physical next
slot at every synchronized prefix. Seed dates, tie order and both caps are
the original ones. -/
theorem winner_from_physical_marks (M : Model V C) (b b' : Edges V) (s t : State V C)
    (H K : List (Event V)) (pH : s.history<+:H) (qK : t.history<+:K) {n : ℕ}
    (room : s.history.length≤n) (dates : s.history.map Event.time=t.history.map Event.time)
    (labels : s.history.map Event.vertex=t.history.map Event.vertex) (ranks : s.services=t.services)
    (pad pad' : V → Event V → Bool) (post post' : V → Fin n → Bool)
    (pos : ∀ v∈M.slow,0<M.threshold v)
    (same : ∀ v∈M.slow,v∉M.seed → physicalJTape M b H pad post v=physicalJTape M b' K pad' post' v)
    (T : Finset V) : winner M T b s=winner M T b' t := by
  have length : s.history.length=t.history.length := by simpa using congrArg List.length labels
  have cal : calendar M.slow M.seed T M.threshold M.delay b s.history=
      calendar M.slow M.seed T M.threshold M.delay b' t.history := by
    unfold calendar
    apply biUnion_congr rfl
    intro v _
    by_cases slow : v∈M.slow
    · have born : birth M.seed M.threshold b s.history v=birth M.seed M.threshold b' t.history v := by
        by_cases seed : v∈M.seed
        · simp [birth,seed]
        exact birth_from_physical_tape M b b' _ _ _ _ pH qK room dates pad pad' post post'
          v (pos v slow) (same v slow seed)
      simp only [proposal,labels,born]
    · simp [proposal,slow]
  simp only [winner,length,ranks,cal]

omit [Fintype V] [LinearOrder V] in
/-- Agreement on the unentered ordinary targets preserves all ordered first
contact roots, including multiple simultaneous contacts inside one component. -/
theorem contacts_from_unseen (component : V → Option C) (u : V) (b b' : Edges V)
    (blocked seen : Finset C) (vs : List V)
    (agree : ∀ v∈vs,∀ c,component v=some c → c∉seen → c∉blocked → b s(u,v)=b' s(u,v)) :
    contacts component u b blocked vs seen=contacts component u b' blocked vs seen := by
  induction vs generalizing seen with
  | nil => rfl
  | cons v vs ih =>
    have rest (s : Finset C) (sub : seen⊆s) :
        contacts component u b blocked vs s=contacts component u b' blocked vs s :=
      ih s (fun w hw c hc fresh => agree w (List.mem_cons_of_mem _ hw) c hc (fun h => fresh (sub h)))
    cases hv : component v with
    | none => simpa [contacts,hv] using rest seen (by rfl)
    | some c =>
      by_cases active : c∉blocked ∧ c∉seen
      · have edge := agree v List.mem_cons_self c hv active.2 active.1
        simp only [contacts,hv,edge]
        split
        · rw [rest _ (subset_insert _ _)]
        · exact rest _ (by rfl)
      · have off : ¬(c∉blocked ∧ c∉seen ∧ b s(u,v)=true) := fun h => active ⟨h.1,h.2.1⟩
        have off' : ¬(c∉blocked ∧ c∉seen ∧ b' s(u,v)=true) := fun h => active ⟨h.1,h.2.1⟩
        simpa only [contacts,hv,if_neg off,if_neg off'] using rest seen (by rfl)

end GTAll.Service
