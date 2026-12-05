import GTAll.DeadlineConditionalAtom
import GTAll.DeadlineFullOriginalCoordinates
import GTAll.DeadlineActualBernstein

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Revealment GTAll.Clocks
open Classical
local instance (priority := 2000) atomVertexEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
attribute [local irreducible] fullState withDelay liftFree

/-- The deadline probability for each fixed environment and exact seed set
as an ordinary conditional probability computed from the original full graph
and its independent duration vector. Holds for every time and both exact caps. -/
theorem actual_graph_conditional_deadline {n k : ℕ} (r : Fin n → ℕ)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k)
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (l u K cap : ℕ) (τ : ℝ) {p : ℝ} (hp : 0<p) (p1 : p<1) :
    let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let D := randomEdges M.slow
    let order := graphInitial r H S.val (labelOrder ord)
    let B := Measure.pi (fun _ : ↥D => coin p p1.le)
    let P := Measure.pi (fun _ : Address n (Fin n) => coin p p1.le)
    let matchH (x : Address n (Fin n) → Bool) := (graph x).induce {v | r v=1}=H
    let state (b : Bits ↥D) (E : Fin n → ℝ) := fullState (withDelay M E) order (liftFree D b) τ
    let ok (s : State (Fin n) H.ConnectedComponent) :=
      l≤s.services ∧ s.services<u ∧ u<K ∧ s.history.length≤cap
    0<P.real {x | matchH x} ∧
    (P.prod (clockProduct n)).real {x | matchH x.1 ∧ ok (fullState (withDelay M x.2) order (fun e => x.1 (.inl e)) τ)} /
      P.real {x | matchH x} = (B.prod (clockProduct n)).real {z | ok (state z.1 z.2)} := by
  let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let D := randomEdges M.slow
  let order := graphInitial r H S.val (labelOrder ord)
  let state (z : Bits ↥D × (Fin n → ℝ)) := fullState (withDelay M z.2) order (liftFree D z.1) τ
  let U := {z | l≤(state z).services ∧ (state z).services<u ∧ u<K ∧ (state z).history.length≤cap}
  have geo : Geometry M := by
    constructor
    · intro v hv
      have ht : 2≤r v := (mem_filter.mp hv).2
      simp [M,graphModel,ordinaryComponent,show r v≠1 by omega]
    · intro c root v; simp [M,graphModel,graphWalk,labelOrder_covers]
    · intro c root; exact (labelOrder_unique (walk c root)).filter _
  have fixed : ∀ z∈order,M.component z.2=some z.1 := by
    rintro ⟨c,v⟩ hv
    exact ((graph_initial_mem r H S.val _ v c).mp hv).2.1
  have fail : MeasurableSet Uᶜ := measurable_deadline_failure (Ω:=Fin n → ℝ) M geo
    (fun v (x : Fin n → ℝ) => x v) (fun v => measurable_pi_apply v) order
    (graph_initial_nodup r H S.val _ (labelOrder_unique _)) fixed τ l u K cap
  have ok : MeasurableSet U := by simpa only [compl_compl] using fail.compl
  have law := conditional_on_actual_induced_graph n r H hp p1 (clockProduct n) U ok
  have same (x : Address n (Fin n) → Bool) (d : Fin n → ℝ) : state ((fun e => x (.inl e.val)),d)=
      fullState (withDelay M d) order (fun e => x (.inl e)) τ :=
    full_delayed_state_on_free_edges M geo order d (fun e => x (.inl e)) τ
  let matchH (x : Address n (Fin n) → Bool) := (graph x).induce {v | r v=1}=H
  let okState (s : State (Fin n) H.ConnectedComponent) := l≤s.services ∧ s.services<u ∧ u<K ∧ s.history.length≤cap
  let old : Set ((Address n (Fin n) → Bool) × (Fin n → ℝ)) :=
    {x | matchH x.1 ∧ okState (state ((fun e => x.1 (.inl e.val)),x.2))}
  let raw : Set ((Address n (Fin n) → Bool) × (Fin n → ℝ)) :=
    {x | matchH x.1 ∧ okState (fullState (withDelay M x.2) order (fun e => x.1 (.inl e)) τ)}
  have eqSet : old=raw := by
    ext x
    change (matchH x.1 ∧ okState (state ((fun e => x.1 (.inl e.val)),x.2))) ↔ _
    exact and_congr_right (fun _ => iff_of_eq (congrArg okState (same x.1 x.2)))
  let P := Measure.pi (fun _ : Address n (Fin n) => coin p p1.le)
  let B := Measure.pi (fun _ : ↥D => coin p p1.le)
  change 0<P.real {x | matchH x} ∧ (P.prod (clockProduct n)).real old / P.real {x | matchH x} = (B.prod (clockProduct n)).real U at law
  rw [eqSet] at law
  exact law

end GTAll.Service
