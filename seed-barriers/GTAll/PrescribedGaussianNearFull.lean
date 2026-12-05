import GTAll.PrescribedGaussianResidualGraphList
namespace GTAll.Prescribed
open MeasureTheory Filter Topology Real Set GTAll.GraphPorts GTAll.Clocks GTAll.ClockMargins GTAll.GaussianLimit GTAll.ERCenter

/-- Printed near-full Gaussian law for every admissible allowance. -/
theorem gaussian_near_full_activation (c C q β : ℝ) (cp : 0<c) (qp : 0<q)
    (βp : 0<β) (βq : β<q) (βhalf : β<1/2) (e : ℕ → ℝ)
    (j : ∀ n,Fin n → ℕ) (graph : ∀ n,listGraphical (j n)) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧ ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    (precision : Tendsto (fun n : ℕ => (n:ℝ)*(e n)^2/(d n)^2) atTop atTop)
    (positive : ∀ᶠ n in atTop,0<e n) (vanish : Tendsto e atTop (𝓝 0))
    (loss : Tendsto (fun n => binomialDeficiency (j n) β (ν n)) atTop (𝓝 0)) :
    let r (n : ℕ) := (n:ℝ)*binomialDeficiency (j n) β (ν n)+n*e n
    let F n := response (j n) (d n) (thresholdCDF (ν n))
    let B n := b (j n) (d n) (thresholdCDF (ν n))
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let α n := sSup (GTAll.barrier (F n) '' Icc 0 β)
    let w (n : ℕ) := sqrt (n*(B n/A n))
    (∀ᶠ n in atTop,0<B n) → Tendsto (fun n : ℕ => n*(B n)^3/A n) atTop atTop →
    ∀ ε>0,∀ᶠ n in atTop,∀ a : Fin (n+1),
      |listIgnitionProbability (j n) (graph n) (ν n) ⌈(n:ℝ)-r n⌉₊ a - standardCDF (((a.val:ℝ)-n*α n)/w n)|<ε := by
  intro r F B A α w bp strong
  let target (n : ℕ) := ⌈(n:ℝ)-r n⌉₊
  have total := loss.add vanish
  rw [add_zero] at total
  have room : ∀ᶠ n : ℕ in atTop,0<e n ∧ ⌈(1/2:ℝ)*n⌉₊≤target n ∧
      target n≤⌈(n:ℝ)-n*binomialDeficiency (j n) β (ν n)-n*e n⌉₊ := by
    filter_upwards [positive,total.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n ep tiny
    have small := mul_le_mul_of_nonneg_left tiny.le (Nat.cast_nonneg (α:=ℝ) n)
    dsimp only [target,r]
    refine ⟨ep,Nat.ceil_mono ?_,Nat.ceil_mono ?_⟩
    · linarith only [small]
    · rw [sub_add_eq_sub_sub]
  exact gaussian_residual_window_for_graphical_lists c C q β (1/2) cp qp βp βq βhalf (by norm_num)
    target e j graph d ν dg degrees atoms precision room bp strong
end GTAll.Prescribed
