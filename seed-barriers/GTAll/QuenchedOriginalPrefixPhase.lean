import GTAll.QuenchedCDFFourierLimit
import GTAll.ConditionalPrefixWindow
import GTAll.ReferenceEnvironmentData
namespace GTAll.ERCenter
open Set ProbabilityTheory MeasureTheory Filter Topology Real GTAll.Rows GTAll.Marks GTAll.Clocks GTAll.Quenched GTAll.GaussianLimit
local instance prefixPhaseSeedSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance prefixPhaseSeedDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
local instance prefixPhaseOrderSpace {n : ℕ} : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance prefixPhaseOrderDiscrete {n : ℕ} : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-- Annealed phase of the first igniting permutation prefix about the actual
deterministic manuscript center, with the original graph and thresholds. -/
theorem original_deterministic_center_prefix_phase {d : ℕ → ℝ} (c q₀ L κ : ℝ) (cp : 0<c) (qp : 0<q₀)
    (kp : 0<κ) (kq : κ<q₀) (large : 1+16*c/q₀<L/2) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q₀≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) :
    let g n := thresholdCDF (ν n)
    let k (n : ℕ) := firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n))
    let C (n : ℕ) := height n (d n/n) (g n) (k n)
    let w (n : ℕ) := sqrt (n/((ν n).real {2}*d n^3))
    let P n := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure.prod
      ((Measure.pi (fun _ : Fin n => ν n)).prod (Measure.pi (fun _ : Address n (Fin n) => μ n)))
    let F n := fun z : Equiv.Perm (Fin n) × ReferenceInput n =>
      ((firstPrefixHit (graph z.2.2) z.2.1 z.1 ⌈κ*n⌉₊:ℝ)-C n)/w n
    ∀ t : ℝ,Tendsto (fun n => charFun ((P n).map (F n)) t) atTop
      (𝓝 (Complex.exp (-((c*t^2:ℝ):ℂ)/2))) := by
  intro g k C w P F t
  let target := gaussianReal 0 ⟨c,cp.le⟩
  haveI (n : ℕ) : IsProbabilityMeasure (P n) := by
    change IsProbabilityMeasure ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure.prod (referenceEnvironmentLaw ν μ n))
    infer_instance
  have mF (n : ℕ) : Measurable (F n) := measurable_of_countable _
  letI (n : ℕ) : IsProbabilityMeasure ((P n).map (F n)) := isProbabilityMeasure_map (mF n).aemeasurable
  have cdf := original_prefix_centered_cdf c q₀ L κ cp qp kp kq large pos lower upper ν μ atoms edge
  have targetCut (x : ℝ) : target.real (Iic x)=standardCDF (x/sqrt c) := by
    have scale : (gaussianReal 0 1).map (fun y : ℝ => sqrt c*y)=target := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext; simp [sq_sqrt cp.le]
    rw [←scale,map_measureReal_apply (show Measurable (fun y : ℝ => sqrt c*y) by fun_prop) measurableSet_Iic]
    apply congrArg (gaussianReal 0 1).real
    ext y
    change sqrt c*y≤x ↔ y≤x/sqrt c
    rw [le_div_iff₀ (sqrt_pos.mpr cp),mul_comm]
  have cuts (x : ℝ) : Tendsto (fun n => ((P n).map (F n)).real (Iic x)) atTop (𝓝 (target.real (Iic x))) := by
    simp only [targetCut,map_measureReal_apply (mF _) measurableSet_Iic]
    exact cdf x
  have lim := phase_limit_of_all_cuts atTop (fun n => (P n).map (F n)) target cuts t
  have normal : charFun target t=Complex.exp (-((c*t^2:ℝ):ℂ)/2) := by
    dsimp only [target]
    rw [charFun_gaussianReal]
    congr 1; push_cast; ring
  simpa only [normal] using lim
end GTAll.ERCenter
