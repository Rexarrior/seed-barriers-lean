import GTAll.QueuePrintedEnvironment
import GTAll.EarlyQueueRates

namespace GTAll.Service
open MeasureTheory Real Filter Topology GTAll.Marks GTAll.Quenched
open Classical

/-- Nonnegativity of the original truncated error, directly on the graph
that supplied the environment and on its exact uniform seed law. -/
theorem original_queue_error_nonnegative (n N f : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (p w : ℝ) (wn : 0≤w) (edge : p<1)
    (k : ∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (kn : ∀ r H,k r H≤n)
    (o : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),EarlyServiceOrders r H)
    (gate : ∀ r : Fin n → ℕ,Set (SimpleGraph (Ordinary r))) :
    0≤originalQueueExpectation n N f ν p w edge k kn o gate := by
  unfold originalQueueExpectation
  apply integral_nonneg
  intro r
  apply integral_nonneg
  intro y
  dsimp only
  split_ifs
  · apply integral_nonneg
    intro S
    apply le_min zero_le_one
    apply div_nonneg _ wn
    unfold earlyGraphSupremum physicalQueueRemainder
    exact GTAll.Path.running_nonneg _ _
  · exact le_rfl

/-- The original five-term expectation itself tends to zero along sequences
of positive threshold laws, with their own q₂ and environment-chosen seeds.
Finite invalid edge probabilities are given zero in this total sequence. -/
theorem original_queue_error_tends_to_zero {d : ℕ → ℝ} {c B₀ C₀ : ℝ}
    (cp : 0<c) (Bp : 0<B₀) (Kp : 0≤C₀) (positive : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (C_A : ℝ) (N : ℕ → ℕ) (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (support : ∀ᶠ n in atTop,∀ᵐ j ∂ν n,0<j) (qpos : ∀ᶠ n in atTop,0<(ν n).real {2})
    (k : ∀ n,∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (kn : ∀ n r H,k n r H≤n)
    (budget : ∀ᶠ n in atTop,∀ r H,(k n r H:ℝ)≤C₀*n/(d n)^4)
    (o : ∀ n,∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),EarlyServiceOrders r H) :
    Tendsto (fun n =>
      let q := (ν n).real {2}
      let w := sqrt (n/(q*(d n)^3))
      if edge : d n/n<1 then originalQueueExpectation n (N n) ⌊B₀*n/(d n)^4⌋₊ (ν n) (d n/n) w edge
        (k n) (kn n) (o n) (fun r => earlyEnvironmentGate r c (d n) q C_A) else 0) atTop (𝓝 0) := by
  let q n := (ν n).real {2}
  let rate n := (d n)^(-(1/2):ℝ)+sqrt n/(d n)^(9/2:ℝ)+sqrt ((d n)^5/n)+
    (sqrt (n/(q n*(d n)^3)))⁻¹+(d n)^5/n
  have qr : ∀ᶠ n in atTop,q n∈Set.Icc 0 1 := Eventually.of_forall (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
  have van : Tendsto rate atTop (𝓝 0) := manuscript_queue_rate positive qr lower upper
  obtain ⟨C,_,bound⟩ := original_queue_on_manuscript_environment cp Bp Kp positive lower upper
  apply squeeze_zero' _ _ (show Tendsto (fun n => C*rate n) atTop (𝓝 0) by
    simpa only [mul_zero] using (tendsto_const_nhds.mul van : Tendsto _ _ (𝓝 (C*0))))
  · filter_upwards [bound] with n h
    dsimp only
    rw [dif_pos h.2.2.1]
    exact original_queue_error_nonnegative n _ _ (ν n) _ _ (sqrt_nonneg _) _ _ _ _ _
  · filter_upwards [bound,support,qpos,budget] with n h s qp b
    dsimp only
    rw [dif_pos h.2.2.1]
    exact h.2.2.2 C_A (N n) (ν n) s (k n) (kn n) b (o n) h.2.2.1 qp

end GTAll.Service
