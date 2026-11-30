import GTAll.DelayAverage

namespace GTAll.Energy
open Finset MeasureTheory GTAll.Revealment
open Classical
variable {ι Ω σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [MeasurableSpace σ] [MeasurableSingletonClass σ]
  [MeasurableSpace Ω]

/-- Fubini with the same finitely supported seed law for every frozen
    graph and every numerical delay. Exact-size seed sets can serve
    directly as the type σ. -/
theorem joint_seed_energy (ν : Measure σ) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ι → ℝ) (hp : ∀ e,0<p e ∧ p e<1) (φ : σ → Bits ι → Ω → ℂ)
    (m : ∀ s b,Measurable (φ s b)) (unit : ∀ s b ω,‖φ s b ω‖≤1) (C : ℝ)
    (each : ∀ s,(∫ ω,dirichlet p (fun b => φ s b ω) ∂μ) ≤ C) :
    (∫ ω,dirichlet p (fun b => ∫ s,φ s b ω ∂ν) ∂μ) ≤ C := by
  let Z (b : Bits ι) (ω : Ω) := ∫ s,φ s b ω ∂ν
  let en (s : σ) (ω : Ω) := dirichlet p (fun b => φ s b ω)
  let wt (s : σ) : ℝ := ν.real {s}
  have weights : (∑ s,wt s)=1 := by
    calc
      _ = ∫ _ : σ,(1:ℝ) ∂ν := by rw [integral_fintype _ Integrable.of_finite]; simp [wt]
      _ = 1 := by simp
  have mz (b : Bits ι) : Measurable (Z b) := by
    simp only [Z,integral_fintype _ Integrable.of_finite]
    exact Finset.measurable_sum _ (fun s _ => (m s b).const_smul _)
  have uz (b : Bits ι) (ω : Ω) : ‖Z b ω‖≤1 := by
    have bd := norm_integral_le_integral_norm (fun s => φ s b ω) (μ:=ν)
    exact bd.trans ((integral_mono Integrable.of_finite (integrable_const (μ:=ν) 1) (fun s => unit s b ω)).trans_eq (by simp))
  have ie s : Integrable (en s) μ := phase_energy_integrable p μ (φ s) (m s) (unit s)
  have rhs ω : (∫ s,en s ω ∂ν)=∑ s,wt s*en s ω := by simp [integral_fintype _ Integrable.of_finite,wt]
  have bound (ω) : dirichlet p (fun b => Z b ω) ≤ ∑ s,wt s*en s ω := (dirichlet_seed_average ν p hp
    (fun b s => φ s b ω)).trans_eq (rhs ω)
  have result := integral_mono (phase_energy_integrable p μ Z mz uz) (integrable_finset_sum _ (fun s _ => (ie s).const_mul _)) bound
  rw [integral_finset_sum _ (fun s _ => (ie s).const_mul _)] at result
  simp_rw [integral_const_mul] at result
  exact result.trans ((sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (each s) measureReal_nonneg)).trans_eq
    (by rw [←sum_mul,weights,one_mul]))

end GTAll.Energy
