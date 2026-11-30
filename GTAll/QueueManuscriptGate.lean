import GTAll.QueueAllSupremum
import GTAll.QueuePositiveSupport

namespace GTAll.Service
open Finset MeasureTheory Real Filter Topology GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Revealment
open Classical

/-- The original early-supremum estimate on the manuscript gate for every iid positive threshold law. Positivity is imposed only on the law. The gate can be evaluated literally on all threshold assignments, even those outside the support. -/
theorem manuscript_early_queue_gate {d : ℕ → ℝ} {c B₀ C₀ : ℝ} (cp : 0<c) (Bp : 0<B₀) (Kp : 0≤C₀)
    (positive : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∃ C>0,∀ᶠ n : ℕ in atTop,0<n ∧ 0<d n/n ∧ d n/n<1 ∧
    ∀ (q : ℝ),0<q → q≤1 → ∀ (N : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
      (k : ∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (kn : ∀ r H,k r H≤n)
      (o : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),EarlyServiceOrders r H)
      (gate : ∀ r : Fin n → ℕ,Set (SimpleGraph (Ordinary r))) (edge : d n/n<1) (_support : ∀ᵐ j ∂ν,0<j),
    let f := ⌊B₀*n/(d n)^4⌋₊
    let w := sqrt (n/(q*(d n)^3))
    (∀ r H,H∈gate r → |d n*(1-(Fintype.card (Ordinary r):ℝ)*(d n/n))-c|≤c/8 ∧
      ordinaryPower H 2≤2*n/c ∧ ordinaryPower H 3≤2*n*(d n)^2/c^3 ∧ (k r H:ℝ)≤C₀*n/(d n)^4) →
    originalQueueExpectation n N f ν (d n/n) w edge k kn o gate≤
      C*((d n)^(-(1/2):ℝ)+sqrt n/(d n)^(9/2:ℝ)+sqrt ((d n)^5/n)+w⁻¹+(d n)^5/n) := by
  obtain ⟨C,Cp,uniform⟩ := manuscript_original_queue_supremum cp Bp Kp positive lower upper
  refine ⟨C,Cp,?_⟩
  filter_upwards [uniform] with n bound
  obtain ⟨nz,p,e,step⟩ := bound
  refine ⟨nz,p,e,?_⟩
  intro q qp q1 N ν _ k kn o gate edge support
  dsimp only
  intro mask
  rw [original_queue_positive_support n N _ ν support _ _ edge k kn o gate]
  exact step q qp q1 N ν k kn o _ edge (fun r H h => ⟨h.1,mask r H h.2⟩)

end GTAll.Service
