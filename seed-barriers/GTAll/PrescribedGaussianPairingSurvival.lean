import GTAll.PrescribedGaussianFullBridge
import GTAll.PrescribedWindowEarlyUniform

namespace GTAll.Prescribed
open Filter Topology MeasureTheory Real Set GTAll.ERCenter GTAll.Clocks GTAll.ClockMargins GTAll.GaussianLimit
local instance comparisonSurvivalSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance comparisonSurvivalSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Under the unconditioned pairing law the actual cascade survives
through the manuscript comparison time h* with probability Φ(x)+o(1)
uniformly over every bounded exact seed coordinate. -/
theorem original_survival_at_comparison_time (c C q₀ β : ℝ) (cp : 0<c)
    (qp : 0<q₀) (βp : 0<β) (βq : β<q₀) (β1 : β<1)
    (j : ∀ n,Fin n → ℕ) (d z : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (k : ℕ → ℕ) (idx : ∀ n,Fin (endCount (k n)) ≃ (Σ i,Fin (j n i)))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q₀≤(ν n).real {2}) :
    let g n := thresholdCDF (ν n)
    let F n := response (j n) (d n) (g n)
    let B n := b (j n) (d n) (g n)
    let A n := K (j n) (d n) (g n)
    let α n := GTAll.barrier (F n) (z n)
    let t n := B n/A n
    let w (n : ℕ) := sqrt (n*t n)
    (∀ᶠ n in atTop,z n∈Icc 0 β ∧ ∀ y∈Icc 0 β,GTAll.barrier (F n) y≤α n) →
    (∀ᶠ n in atTop,0<B n) → Tendsto (fun n : ℕ => n*(B n)^3/A n) atTop atTop →
    let J (n : ℕ) := (d n)^2+log ((n:ℝ)+2)
    let u n := clockTime (16*t n)
    let r n := max ((A n*J n/n)^((6:ℝ)⁻¹)/A n) (u n)
    let x (n : ℕ) (a : Fin (n+1)) := ((a.val:ℝ)-n*α n)/w n
    let survival (n : ℕ) (a : Fin (n+1)) := (inputLaw (j n) (fun _ => ν n) a.val
      (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt)).real
      (passedPhysicalHorizon (idx n) (r n))
    ∀ X : ℝ,∀ ε>0,∀ᶠ n in atTop,∀ a,|x n a|≤X → |survival n a-standardCDF (x n a)|<ε := by
  intro g F B A α t w mx bp strong J u r x survival X ε ep
  obtain ⟨L,_,M,_,price⟩ := original_gaussian_full_bridge c C q₀ β cp qp βp βq β1 j d z ν dg k idx degrees atoms mx bp strong X
  have early := original_early_survival_uniform c C q₀ β cp qp βp βq β1 j d z ν dg k idx degrees atoms mx bp strong X (ε/2) (half_pos ep)
  have lim := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp strong).const_mul M
  rw [mul_zero] at lim
  filter_upwards [early,price,lim.eventually (gt_mem_nhds (half_pos ep))] with n atEarly atPrice cheap
  intro a co
  let ha : a.val≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt
  let P := inputLaw (j n) (fun _ => ν n) a.val ha
  letI : IsProbabilityMeasure P := input_probability (j n) (fun _ => ν n) a.val ha
  let U := passedPhysicalHorizon (idx n) (u n)
  let R := passedPhysicalHorizon (idx n) (r n)
  have loss := atPrice a.val ha co
  have tiny : P.real (U \ R)<ε/2 := (loss.1.trans loss.2).trans_lt
    (by simpa only [Function.comp_apply,div_eq_mul_inv] using cheap)
  have sub : R⊆U := by
    intro v hv
    by_cases ends : Nonempty (Fin (endCount (k n)))
    · simp only [R,passedPhysicalHorizon,mem_setOf_eq,dif_pos ends] at hv
      simpa only [U,passedPhysicalHorizon,mem_setOf_eq,dif_pos ends] using lt_of_le_of_lt (le_max_right _ _) hv
    · simp [R,passedPhysicalHorizon,ends] at hv
  have mono := measureReal_mono (μ:=P) sub
  have split : U⊆(U \ R)∪R := by intro v hv; by_cases h : v∈R; exact Or.inr h; exact Or.inl ⟨hv,h⟩
  have upper := (measureReal_mono (μ:=P) split).trans (measureReal_union_le _ _)
  have normal := abs_lt.mp (atEarly a co)
  change -(ε/2)<P.real U-standardCDF (x n a) ∧ P.real U-standardCDF (x n a)<ε/2 at normal
  change |P.real R-standardCDF (x n a)|<ε
  exact abs_lt.mpr ⟨by linarith only [normal.1,tiny,upper],by linarith only [normal.2,mono,ep]⟩
end GTAll.Prescribed
