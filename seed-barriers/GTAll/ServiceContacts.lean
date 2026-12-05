import GTAll.ServiceCalendar

namespace GTAll.Service

open Finset GTAll.Revealment
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- Produce the ordered first contact (component, root) pairs, scanning the
    fixed vertex labels. Seen components include those served in prior bundles. -/
def contacts (component : V → Option C) (source : V) (b : Edges V)
    (blocked : Finset C) : List V → Finset C → List (C × V)
  | [],_ => []
  | v :: vs,seen =>
    match component v with
    | none => contacts component source b blocked vs seen
    | some c =>
      if c ∉ blocked ∧ c ∉ seen ∧ b s(source,v) = true then
        (c,v) :: contacts component source b blocked vs (insert c seen)
      else contacts component source b blocked vs seen

/-- Removing entire untouched components or an unserved nonordinary vertex
    does not change any original first-contact root or its scan order. -/
theorem contacts_delete (component : V → Option C) (D : Finset V) (B T : Finset C)
    (whole : ∀ v c, component v = some c → (v ∈ D ↔ c ∈ B))
    (u : V) (hu : u ∉ D) (b : Edges V) (vs : List V) (seen : Finset C)
    (untouched : ∀ t ∈ contacts component u b T vs seen,t.1 ∉ B) :
    contacts component u (GTAll.Energy.exterior (incident D) b) (T ∪ B) vs seen =
      contacts component u b T vs seen := by
  induction vs generalizing seen with
  | nil => rfl
  | cons v vs ih =>
    cases hv : component v with
    | none =>
      simp only [contacts,hv] at untouched ⊢
      exact ih _ untouched
    | some c =>
      simp only [contacts,hv] at untouched ⊢
      by_cases h : c ∉ T ∧ c ∉ seen ∧ b s(u,v) = true
      · simp only [if_pos h,List.mem_cons] at untouched
        have hc := untouched (c,v) (Or.inl rfl)
        have hd : v ∉ D := fun z => hc ((whole v c hv).mp z)
        have h' : c ∉ T ∪ B ∧ c ∉ seen ∧
            GTAll.Energy.exterior (incident D) b s(u,v) = true :=
          ⟨fun z => (mem_union.mp z).elim h.1 hc,h.2.1,(surviving_edge D b hu hd).trans h.2.2⟩
        rw [if_pos h',if_pos h]
        congr 1
        exact ih _ (fun t ht => untouched t (Or.inr ht))
      · have h' : ¬(c ∉ T ∪ B ∧ c ∉ seen ∧
            GTAll.Energy.exterior (incident D) b s(u,v) = true) := by
          rintro ⟨ht,hs,hx⟩
          have hd : v ∉ D := fun z => ht (mem_union_right _ ((whole v c hv).mp z))
          exact h ⟨fun z => ht (mem_union_left _ z),hs,(surviving_edge D b hu hd).symm.trans hx⟩
        simp only [if_neg h,if_neg h'] at untouched ⊢
        exact ih _ untouched

/-- The traversal may use the frozen graph H and the first contact root. This
    includes the fixed legal labeled breadth-first order used in the article. -/
def expand (walk : C → V → List V) (time : ℝ) (a : ℕ) (hits : List (C × V)) :
    List (Event V) :=
  hits.flatMap fun t => (walk t.1 t.2).map (fun v => ⟨v,time,a+1⟩)

omit [Fintype V] [LinearOrder V] in
theorem entering_contact (component : V → Option C) (u : V) (b : Edges V) (T : Finset C)
    (vs : List V) (seen : Finset C) {c : C} {v : V}
    (enters : (c,v) ∈ contacts component u b T vs seen) :
    component v = some c ∧ b s(u,v) = true ∧ c ∉ T ∧ c ∉ seen := by
  induction vs generalizing seen with
  | nil => simp [contacts] at enters
  | cons w ws ih =>
    cases hw : component w with
    | none =>
      simp only [contacts,hw] at enters
      exact ih _ enters
    | some d =>
      simp only [contacts,hw] at enters
      split at enters
      · rename_i h
        rcases List.mem_cons.mp enters with eq | tail
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact ⟨hw,h.2.2,h.1,h.2.1⟩
        · obtain ⟨hc,hx,ht,hs⟩ := ih _ tail
          exact ⟨hc,hx,ht,fun z => hs (mem_insert_of_mem z)⟩
      · exact ih _ enters

end GTAll.Service
