import GTAll.DeadlinePhysicalPrefix
import GTAll.OriginalPhaseEnergy
import GTAll.ClockLaw

namespace GTAll.Service
open Finset MeasureTheory GTAll.Revealment GTAll.Energy GTAll.Clocks
open Classical
local instance (priority := 2000) deadlineOriginalVertexEq {n : ℕ} : DecidableEq (Vertex n) :=
  (inferInstance : LinearOrder (Vertex n)).toDecidableEq

/-- At fixed threshold vector, ordinary graph and exact seed set, the
deadline failure is bounded by three explicit events on the same
original edge bits and per-label delays. The discrete checkpoint
includes completions from the last outside service. -/
theorem original_deadline_failure_decomposition {n a : ℕ} (r : Vertex n → ℕ)
    (H : SimpleGraph {v // r v=1}) [DecidableRel H.Adj] [DecidableEq H.ConnectedComponent]
    (S : ExactSeeds n a) (timeZero scan : Equiv.Perm (Vertex n))
    (walk : H.ConnectedComponent → Vertex n → Equiv.Perm (Vertex n))
    (cap K l u : ℕ) (lu : l≤u) (ku : u<K) (τ : ℝ) {p : ℝ} (hp : 0<p) (p1 : p<1) :
    let N := Fintype.card (Vertex n)
    let M (w : Vertex n → ℝ) := graphModel r H S.val w (labelOrder scan) (graphWalk r H walk) N (N+1) none
    let order := graphInitial r H S.val (labelOrder timeZero)
    let s := initial order ∅
    let I := randomEdges (M (fun _ => 0)).slow
    let P := (cube (fun _ : ↥I => p) (fun _ => ⟨hp,p1⟩)).prod (Measure.pi (fun _ : Vertex n => lifetime))
    let trace (z : Bits ↥I × (Vertex n → ℝ)) := bundles (M z.2) ∅ ∅ (liftFree I z.1) (N+1) s
    let checkpoint (z : Bits ↥I × (Vertex n → ℝ)) := ((trace z).take u).foldl (appendBundle (M z.2)) s
    let st (z : Bits ↥I × (Vertex n → ℝ)) := fullState (M z.2) order (liftFree I z.1) τ
    let G := {z | u≤(trace z).length ∧ (checkpoint z).history.length≤cap}
    P.real {z | ¬(l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (st z).history.length≤cap)} ≤
      P.real Gᶜ+P.real {z | z∈G ∧ ∃ q∈(trace z).take l,τ<q.source.time}+
      P.real {z | z∈G ∧ ∀ q∈(trace z).take u,q.source.time≤τ} := by
  dsimp only
  let N := Fintype.card (Vertex n)
  let M (w : Vertex n → ℝ) := graphModel r H S.val w (labelOrder scan) (graphWalk r H walk) N (N+1) none
  let order := graphInitial r H S.val (labelOrder timeZero)
  let s := initial order ∅
  let I := randomEdges (M (fun _ => 0)).slow
  let Ω := Bits ↥I × (Vertex n → ℝ)
  let P := (cube (fun _ : ↥I => p) (fun _ => ⟨hp,p1⟩)).prod (Measure.pi (fun _ : Vertex n => lifetime))
  let trace (z : Ω) := bundles (M z.2) ∅ ∅ (liftFree I z.1) (N+1) s
  let st (z : Ω) := fullState (M z.2) order (liftFree I z.1) τ
  let G := {z : Ω | u≤(trace z).length ∧ (((trace z).take u).foldl (appendBundle (M z.2)) s).history.length≤cap}
  let L := {z : Ω | z∈G ∧ ∃ q∈(trace z).take l,τ<q.source.time}
  let U := {z : Ω | z∈G ∧ ∀ q∈(trace z).take u,q.source.time≤τ}
  let D := {z : Ω | ¬(l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (st z).history.length≤cap)}
  have sub : D ⊆ (Gᶜ∪L)∪U := by
    intro z fail
    by_cases good : z∈G
    · by_cases low : ∀ q∈(trace z).take l,q.source.time≤τ
      · by_cases high : ∃ q∈(trace z).take u,τ<q.source.time
        · exact False.elim (fail (physical_deadline_counts (M z.2) rfl ∅ ∅ (liftFree I z.1) (N+1)
            s τ l u K cap rfl ku (lu.trans good.1) low high good.2))
        · exact Or.inr ⟨good,fun q h => le_of_not_gt (fun late => high ⟨q,h,late⟩)⟩
      · push_neg at low; exact Or.inl (Or.inr ⟨good,low⟩)
    · exact Or.inl (Or.inl good)
  exact (measureReal_mono (μ:=P) sub).trans ((measureReal_union_le _ _).trans
    (add_le_add_right (measureReal_union_le _ _) _))

end GTAll.Service
