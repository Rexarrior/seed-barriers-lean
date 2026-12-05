import GTAll.QueueManuscriptGate

namespace GTAll.Service
open Finset MeasureTheory Real Filter Topology GTAll.Quenched GTAll.Marks
open Classical

/-- The no-projection and maximum-component event G at the observed labelled
environment. The final inequality quantifies over every component, including
those containing cycles. -/
noncomputable def earlyEnvironmentGate {n : ℕ} (r : Fin n → ℕ) (c d q C_A : ℝ) :
    Set (SimpleGraph (Ordinary r)) :=
  {H | |d*(1-(Fintype.card (Ordinary r):ℝ)*(d/n))-c|≤c/8 ∧
    ordinaryPower H 2∈Set.Icc (n/(2*c)) (2*n/c) ∧
    ordinaryPower H 3∈Set.Icc (n*d^2/(2*c^3)) (2*n*d^2/c^3) ∧
    (((univ.filter (fun v => r v=2)).card:ℝ)∈Set.Icc (n*q/2) (3*n*q/2)) ∧
    ∀ C : H.ConnectedComponent,((ordinaryBlock r H C).card:ℝ)≤C_A*d^2*Real.log n}

/-- The truncated original-graph estimate eq:qc-sup on exactly the event
printed before the queue lemma. The full threshold law and exact seed budget
are chosen after the common constant and large-n index. -/
theorem original_queue_on_manuscript_environment {d : ℕ → ℝ} {c B₀ C₀ : ℝ}
    (cp : 0<c) (Bp : 0<B₀) (Kp : 0≤C₀) (positive : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∃ C>0,∀ᶠ n : ℕ in atTop,0<n ∧ 0<d n/n ∧ d n/n<1 ∧
    ∀ (C_A : ℝ) (N : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] (_positive : ∀ᵐ j ∂ν,0<j)
      (k : ∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (kn : ∀ r H,k r H≤n)
      (_budget : ∀ r H,(k r H:ℝ)≤C₀*n/(d n)^4)
      (o : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),EarlyServiceOrders r H) (edge : d n/n<1),
    let q := ν.real {2}
    let f := ⌊B₀*n/(d n)^4⌋₊
    let w := sqrt (n/(q*(d n)^3))
    0<q → originalQueueExpectation n N f ν (d n/n) w edge k kn o (fun r => earlyEnvironmentGate r c (d n) q C_A)≤
      C*((d n)^(-(1/2):ℝ)+sqrt n/(d n)^(9/2:ℝ)+sqrt ((d n)^5/n)+w⁻¹+(d n)^5/n) := by
  obtain ⟨C,Cp,valid⟩ := manuscript_early_queue_gate cp Bp Kp positive lower upper
  refine ⟨C,Cp,?_⟩
  filter_upwards [valid] with n h
  obtain ⟨np,p,pe,est⟩ := h
  refine ⟨np,p,pe,?_⟩
  intro C_A N ν _ support k kn budget o edge
  dsimp only
  intro qpos
  apply est (ν.real {2}) qpos measureReal_le_one N ν k kn o _ edge support
  intro r H good
  exact ⟨good.1,good.2.1.2,good.2.2.1.2,budget r H⟩

end GTAll.Service
