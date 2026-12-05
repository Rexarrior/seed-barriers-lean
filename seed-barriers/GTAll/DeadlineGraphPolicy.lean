import GTAll.DeadlinePolicyPartition
import GTAll.DeadlineInitialBranch

namespace GTAll.Service
open GTAll.Clocks Finset MeasureTheory
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

private def listsUnserved (M : Model V C) {n : ℕ} (e : Fin n ↪ V) (s : State V C) :=
  ∀ v∈M.slow,v∉s.history.map Event.vertex → ∃ i,e i=v

omit [Fintype V] in
private theorem remaining_labels (M : Model V C) (b : Edges V) (s : State V C) {n : ℕ}
    (e : Fin (n+1) ↪ V) (j : Fin (n+1)) (all : listsUnserved M e s) :
    listsUnserved M (j.succAboveEmb.trans e) (appendBundle M s (selectedBundle M ∅ b s (e j) 0)) := by
  intro v slow fresh
  have old : v∉s.history.map Event.vertex := fun h => fresh (by simp [appendBundle,h])
  obtain ⟨i,rfl⟩ := all v slow old
  have neq : i≠j := fun eq => fresh (by simp [appendBundle,selectedBundle,eq])
  obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq neq
  exact ⟨a,congrArg e ha⟩

noncomputable def policyActive (M : Model V C) (b : Edges V) {n : ℕ}
    (e : Fin n ↪ V) (s : State V C) := univ.filter (fun i => e i∈waitingSet M ∅ b s)

noncomputable def graphCalendarPolicy (M : Model V C) (b : Edges V) :
    (n k : ℕ) → (Fin n ↪ V) → State V C → CalendarPolicy n
  | 0,_,_,_ => .stop 0
  | n+1,0,_,_ => .stop (n+1)
  | n+1,k+1,e,s =>
    if ok : (policyActive M b e s).Nonempty ∧ s.history.length≤M.massCap ∧ s.services<M.serviceCap then
      .race (policyActive M b e s) ok.1 (fun j => graphCalendarPolicy M b n k
        (j.val.succAboveEmb.trans e) (appendBundle M s (selectedBundle M ∅ b s (e j.val) 0)))
    else .stop (n+1)

omit [Fintype V] in
private theorem graph_policy_valid (M : Model V C) (b : Edges V) (n k : ℕ)
    (e : Fin n ↪ V) (s : State V C) (all : listsUnserved M e s) :
    let p := graphCalendarPolicy M b n k e s
    ∀ l : p.Leaf, fitsCalendar M b (p.branch l).2 e s := by
  dsimp only
  induction n generalizing k s with
  | zero => intro l; trivial
  | succ n ih =>
    cases k with
    | zero => intro l; trivial
    | succ k =>
      generalize eq : graphCalendarPolicy M b (n+1) (k+1) e s=p
      rw [graphCalendarPolicy] at eq
      split at eq
      · rename_i ok
        subst p
        intro l
        obtain ⟨j,l⟩ := l
        refine ⟨(mem_filter.mp j.property).2,?_,?_,ok.2.1,ok.2.2,?_⟩
        · intro v hv
          exact all v (mem_filter.mp hv).1 (mem_filter.mp hv).2.2.1
        · ext i; simp [raceRivals,policyActive]
        · exact ih k _ _ (remaining_labels M b s e j.val all) l
      · subst p; intro l; trivial

local instance (priority := 2000) physicalPolicyFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- Every leaf of the policy built from the original graph passes the
discrete admission test, including terminal leaves of length zero. -/
theorem physical_policy_fits {n : ℕ} (M : Model (Fin n) C) (b : Edges (Fin n))
    (order : List (C × Fin n)) (k : ℕ) :
    let p := graphCalendarPolicy M b n k (Function.Embedding.refl _) (initial order ∅)
    ∀ l : p.Leaf,fitsCalendar M b (p.branch l).2 (Function.Embedding.refl _) (initial order ∅) :=
  graph_policy_valid M b n k _ _ (fun v _ _ => ⟨v,rfl⟩)

/-- The policy uses the frozen graph, seeds and actual two caps and
never conditions on delay values. Almost every original duration
vector has a unique leaf, along which all services up to the leaf are
the actual services with their actual timestamps. -/
theorem physical_policy_realization {n : ℕ} (M : Model (Fin n) C) (g : Geometry M)
    (b : Edges (Fin n)) (order : List (C × Fin n)) (seeded : ∀ a∈order,M.component a.2=some a.1)
    (nod : M.deadline=none) (k : ℕ) :
    let p := graphCalendarPolicy M b n k (Function.Embedding.refl _) (initial order ∅)
    ∀ᵐ d ∂clockProduct n,∃! l : p.Leaf, d∈(p.branch l).2.occurs ∧
      (bundles (withDelay M d) ∅ ∅ b (p.branch l).1 (initial order ∅)).map
        (fun q => (q.source.vertex,q.source.time))=visitCalendar (p.branch l).2 (Function.Embedding.refl _) d 0 := by
  let p := graphCalendarPolicy M b n k (Function.Embedding.refl _) (initial order ∅)
  have all : listsUnserved M (Function.Embedding.refl _) (initial order ∅) := fun v _ _ => ⟨v,rfl⟩
  filter_upwards [calendar_policy_partition p] with d hd
  obtain ⟨l,win,unique⟩ := hd
  exact ⟨l,⟨win,original_initial_branch M g b order seeded nod (p.branch l).2
    (graph_policy_valid M b n k _ _ all l) d win⟩,fun j hj => unique j hj.1⟩

end GTAll.Service
