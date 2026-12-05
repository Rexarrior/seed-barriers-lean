import GTAll.DeadlinePolicyMixture
import GTAll.OriginalPhaseEnergy

namespace GTAll.Service
open Finset MeasureTheory GTAll.Revealment GTAll.Clocks Set Real
open Classical

private theorem uniform_finite_slices {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype Ω] [MeasurableSpace D] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure D) [IsProbabilityMeasure μ] (E : Ω → Set D) (δ : ℝ)
    (slices : ∀ b,μ.real (E b)≤δ) :
    (ν.prod μ).real {z : Ω × D | z.2∈E z.1}≤δ := by
  have eq : {z : Ω × D | z.2∈E z.1}=⋃ b,({b}:Set Ω) ×ˢ E b := by ext z; simp
  rw [eq]
  apply (measureReal_iUnion_fintype_le _).trans
  simp only [measureReal_prod_prod]
  apply (sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (slices b) measureReal_nonneg)).trans_eq
  rw [←sum_mul]
  simp

local instance (priority := 2000) jointTimingFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- On the original joint law of the unexposed edges and per-vertex
exponentials, after fixing thresholds, the ordinary graph and one exact
seed set, the clock comparison on all good physical branches costs one
Bernstein bound at either prescribed endpoint. The two errors may be
dependent. -/
theorem original_joint_endpoint_cost {n k : ℕ} (r : Vertex n → ℕ)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent]
    (S : ExactSeeds n k) (order₀ scan : Equiv.Perm (Vertex n))
    (walk : H.ConnectedComponent → Vertex n → Equiv.Perm (Vertex n))
    (l u : ℕ) (ψ : ℕ → ℝ) {p a m U e : ℝ} (hp : 0<p) (h1 : p<1)
    (mp : 0<m) (vp : 0<U) (ep : 0<e) (slack : 2*a≤m) (an : 0≤a) :
    let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let ord := graphInitial r H S.val (labelOrder order₀)
    let I := randomEdges M.slow
    let P := (cube (fun _ : ↥I => p) (fun _ => ⟨hp,h1⟩)).prod (clockProduct n)
    let E (k : ℕ) (z : Bits ↥I × (Fin n → ℝ)) :=
      z.2∈physicalEndpointException M (liftFree I z.1) ord u k ψ a m U e
    P.real {z | E l z ∨ E u z}≤4*exp (-min (e^2/(8*(4*U))) (e/(4*(2/m)))) := by
  let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let ord := graphInitial r H S.val (labelOrder order₀)
  let I := randomEdges M.slow
  let μ := cube (fun _ : ↥I => p) (fun _ => ⟨hp,h1⟩)
  let E (k : ℕ) (b : Bits ↥I) := physicalEndpointException M (liftFree I b) ord u k ψ a m U e
  let δ := 2*exp (-min (e^2/(8*(4*U))) (e/(4*(2/m))))
  have geom : Geometry M := by
    constructor
    · intro v hv
      have ht : 2≤r v := (mem_filter.mp hv).2
      simp [M,graphModel,ordinaryComponent,show r v≠1 by omega]
    · intro c root v; simp [M,graphModel,graphWalk,labelOrder_covers]
    · intro c root; exact (labelOrder_unique (walk c root)).filter _
  have seeded : ∀ a∈ord,M.component a.2=some a.1 := by
    rintro ⟨c,v⟩ h; exact ((graph_initial_mem r H S.val _ v c).mp h).2.1
  have each (k) (b : Bits ↥I) : (clockProduct n).real (E k b)≤δ :=
    physical_policy_endpoint M geom (liftFree I b) ord seeded rfl u k ψ mp vp ep slack an
  apply (uniform_finite_slices μ (clockProduct n) (fun b => E l b∪E u b) (δ+δ)
    (fun b => (measureReal_union_le _ _).trans (add_le_add (each l b) (each u b)))).trans_eq
  dsimp only [δ]; ring

end GTAll.Service
