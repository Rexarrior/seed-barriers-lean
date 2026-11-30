import GTAll.DeadlinePhysicalSuccess
import GTAll.DeadlineActualBernstein

namespace GTAll.Service
open MeasureTheory GTAll.Quenched GTAll.Revealment GTAll.Clocks
open Classical
local instance (priority := 2000) complementFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
attribute [local irreducible] fullState withDelay liftFree

/-- The failure and success directions for a literal graph-model observation
with the physical exponential clock law. The numerical bound is arbitrary. -/
theorem graph_deadline_complement {n k : ℕ} (r : Fin n → ℕ)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k)
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (τ η : ℝ) (l u K cap : ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S.val (labelOrder ord)
    let D := randomEdges M.slow
    let P := (Measure.pi (fun _ : ↥D => μ)).prod (clockProduct n)
    let st (z : Bits ↥D × (Fin n → ℝ)) := fullState (withDelay M z.2) order (liftFree D z.1) τ
    (P.real {z | ¬(l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (st z).history.length≤cap)}≤η) →
      1-η≤P.real {z | l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (st z).history.length≤cap} := by
  let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let order := graphInitial r H S.val (labelOrder ord)
  let D := randomEdges M.slow
  let P := (Measure.pi (fun _ : ↥D => μ)).prod (clockProduct n)
  have geo : Geometry M := by
    constructor
    · intro v hv
      have ht : 2≤r v := (Finset.mem_filter.mp hv).2
      simp [M,graphModel,ordinaryComponent,show r v≠1 by omega]
    · intro c root v; simp [M,graphModel,graphWalk,labelOrder_covers]
    · intro c root; exact (labelOrder_unique (walk c root)).filter _
  have uniq := graph_initial_nodup r H S.val (labelOrder ord) (labelOrder_unique _)
  have fixed : ∀ z∈order,M.component z.2=some z.1 := by
    rintro ⟨c,v⟩ hv
    exact ((graph_initial_mem r H S.val _ v c).mp hv).2.1
  exact (physical_success_from_failure (Ω:=Fin n → ℝ) M geo (fun v (x : Fin n → ℝ) => x v)
    (fun v => measurable_pi_apply v) order uniq fixed τ l u K cap P η).mp

end GTAll.Service
