import GTAll.ClockDrift
import GTAll.CubeProbability
import Mathlib.Probability.Distributions.Exponential

namespace GTAll.Clocks

open MeasureTheory ProbabilityTheory GTAll.Marks GTAll.ERCenter GTAll.Rows Finset Set

noncomputable def lifetime := expMeasure 1
instance : IsProbabilityMeasure lifetime := isProbabilityMeasureExponential zero_lt_one

noncomputable def expired (u x : ℝ) : Bool := decide (x≤u)
noncomputable def hitProb (u : ℝ) := 1-Real.exp (-u)

theorem expired_measurable (u : ℝ) : Measurable (expired u) := by
  change Measurable (fun x : ℝ => decide (x≤u))
  apply measurable_to_bool
  rw [show (fun x : ℝ => decide (x≤u)) ⁻¹' ({true}:Set Bool)=Iic u by ext x; simp]
  exact measurableSet_Iic

theorem expired_parameter {u : ℝ} (hu : 0≤u) :
    (lifetime.map (expired u)).real {true}=hitProb u := by
  have eq : (expired u) ⁻¹' ({true}:Set Bool)=Iic u := by ext x; simp [expired]
  rw [measureReal_def,Measure.map_apply (expired_measurable u) (measurableSet_singleton _),eq]
  change lifetime.real (Iic u)=_
  rw [← cdf_eq_real]
  simpa [lifetime,hitProb,hu,exponentialCDFReal] using exponentialCDFReal_eq (r:=1) zero_lt_one u

noncomputable def ringCount {j : ℕ} (u : ℝ) (clocks : Fin j → ℝ) :=
  (univ.filter (fun i => expired u (clocks i)=true)).card

/-- The original (unmodified) clocks give the exact binomial law even if the
    physical exploration elsewhere reserves and removes ends before they ring. -/
theorem count_distribution (j : ℕ) (u : ℝ) :
    (Measure.pi (fun _ : Fin j => lifetime)).map (ringCount u)=
      binomLaw (Fin j) (lifetime.map (expired u)) := by
  let m := lifetime.map (expired u)
  haveI : IsProbabilityMeasure m := isProbabilityMeasure_map (expired_measurable u).aemeasurable
  have mp := measurePreserving_pi (fun _ : Fin j => lifetime) (fun _ => m)
    (f:=fun _ => expired u) (fun _ => ⟨expired_measurable u,rfl⟩)
  change _=Measure.map _ (Measure.pi (fun _ : Fin j => m))
  rw [←mp.map_eq,Measure.map_map (measurable_of_countable _) mp.measurable]
  rfl

theorem clock_payoff (j : ℕ) {u : ℝ} (hu : 0≤u) (f : ℕ → ℝ) :
    ∫ w,f (ringCount u w) ∂Measure.pi (fun _ : Fin j => lifetime)=bin (hitProb u) j f := by
  have meas : Measurable (ringCount (j:=j) u) := by
    apply (measurable_of_countable (fun b : Fin j → Bool => (univ.filter (fun i => b i=true)).card)).comp
    exact measurable_pi_lambda _ (fun i => (expired_measurable u).comp (measurable_pi_apply i))
  haveI : IsProbabilityMeasure (lifetime.map (expired u)) := isProbabilityMeasure_map (expired_measurable u).aemeasurable
  rw [←integral_map meas.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    count_distribution,binomial_integral,Fintype.card_fin,expired_parameter hu]

/-- Conditioning only on a row's threshold gives the exact inactive mass
    retained by its original exponential clocks. This includes degree zero. -/
theorem clock_threshold_payoff (j : ℕ) {u : ℝ} (hu : 0≤u) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (∫ w,((j:ℝ)-ringCount u w)*(ν.real (Ioi (ringCount u w))) ∂Measure.pi (fun _ : Fin j => lifetime))=
      j*(1-hitProb u)*(1-bin (hitProb u) (j-1) (thresholdCDF ν)) := by
  have tail (k : ℕ) : ν.real (Ioi k)=1-thresholdCDF ν k := by
    rw [← compl_Iic,measureReal_compl (measurableSet_Iic)]; simp [thresholdCDF]
  calc
    _ = bin (hitProb u) j (fun k => ((j:ℝ)-k)*ν.real (Ioi k)) := clock_payoff j hu _
    _ = _ := by simp_rw [tail]; exact weighted_failures _ _ _

end GTAll.Clocks
