import GTAll.MarkTheorem
import GTAll.PrescribedLaw
import Mathlib.Probability.Variance

namespace GTAll.ERCenter

open MeasureTheory ProbabilityTheory Finset GTAll.Rows GTAll.Marks

/-- Integrate an arbitrary payoff against the actual law of the number of
    successes in a finite independent Bernoulli family, including unbounded payoffs. -/
theorem binomial_integral (I : Type*) [Fintype I] (μ : Measure Bool) [IsProbabilityMeasure μ]
    (f : ℕ → ℝ) :
    ∫ k,f k ∂binomLaw I μ=bin (μ.real {true}) (Fintype.card I) f := by
  classical
  let m := Fintype.card I
  let D := binomLaw I μ
  haveI : IsProbabilityMeasure D := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have ae : ∀ᵐ k ∂D,k ∈ (↑(range (m+1)) : Set ℕ) := by
    apply (ae_map_iff (measurable_of_countable _).aemeasurable (MeasurableSet.of_discrete)).mpr
    exact Filter.Eventually.of_forall (fun w => mem_range.mpr (Nat.lt_succ_of_le
      ((card_filter_le _ _).trans_eq card_univ)))
  have mass (k : ℕ) : D.real {k}=GTAll.Prescribed.mass m k (μ.real {true}) := by
    rw [measureReal_def,binomial_mass]
    simp [GTAll.Prescribed.mass,m,measureReal_def,ENNReal.toReal_sub_of_le
      (prob_le_one (μ:=μ) (s:={true})) ENNReal.one_ne_top]
  rw [GTAll.Prescribed.binomial_payoff]
  change ∫ k, f k ∂D=_
  calc
    _ = ∫ k in (range (m+1):Set ℕ),f k ∂D := by rw [Measure.restrict_eq_self_of_ae_mem (s:=(↑(range (m+1)) : Set ℕ)) ae]
    _ = _ := by simp only [integral_finset _ _ IntegrableOn.finset,mass,smul_eq_mul]; rfl

noncomputable def thresholdCDF (ν : Measure ℕ) (k : ℕ) := ν.real (Set.Iic k)

theorem threshold_crossing_real (t : ℕ) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    (hitLaw t t ν μ).real {true}=bin (μ.real {true}) t (thresholdCDF ν) := by
  let D := binomLaw (Fin t) μ
  haveI : IsProbabilityMeasure D := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have h := binomial_integral (Fin t) μ (thresholdCDF ν)
  rw [Fintype.card_fin] at h
  rw [← h,measureReal_def,threshold_binomial_parameter,Measure.prod_apply_symm MeasurableSet.of_discrete]
  symm
  change (∫ k,(ν (Set.Iic k)).toReal ∂D)=(∫⁻ k, ν (Set.Iic k) ∂D).toReal
  exact integral_toReal (measurable_of_countable _).aemeasurable (.of_forall fun k => measure_lt_top _ _)

/-- Variance of the normalized count on the original labelled graph and its infinite latent
    continuation. The number of nonseeds and the crossing probability are derived from the law. -/
theorem marked_variance {V : Type*} [Fintype V] [DecidableEq V] (n t : ℕ)
    (S : Finset V) (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (h : bin (μ.real {true}) t (thresholdCDF ν)≠1) :
    let m := Fintype.card {v : V // v∉S}
    let Q := bin (μ.real {true}) t (thresholdCDF ν)
    let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
    let X := fun w : (V → ℕ) × Innovations n V => (lastingCount S w.1 (fullTape S w.1 w.2) t : ℝ)
    variance (fun w => (X w-m*Q)/(1-Q)) P=m*Q/(1-Q) := by
  classical
  let m := Fintype.card {v : V // v∉S}
  let Q := bin (μ.real {true}) t (thresholdCDF ν)
  let b := hitLaw t t ν μ
  let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
  let X (w : (V → ℕ) × Innovations n V) := lastingCount S w.1 (fullTape S w.1 w.2) t
  have eq : P.map X=binomLaw {v : V // v∉S} b := full_count_law S ν μ t
  haveI : IsProbabilityMeasure b := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have xm : Measurable X := by
    let f := fun w : (V → ℕ) × Innovations n V => (w.1,prefixTape t (fullTape S w.1 w.2))
    have mf : Measurable f := measurable_fst.prodMk ((prefix_measurable t).comp (fullTape_measurable S))
    exact (measurable_of_countable (fun w => nonseedCount S w.1 w.2 t)).comp mf
  have expect (f : ℕ → ℝ) : ∫ w,f (X w) ∂P=bin Q m f := by
    rw [← integral_map xm.aemeasurable (measurable_of_countable f).aestronglyMeasurable,eq,binomial_integral]
    rw [show b.real {true}=Q from threshold_crossing_real t ν μ]
  let Z (j : ℕ) := ((j:ℝ)-m*Q)/(1-Q)
  have v := seed_variance (μ.real {true}) t m 0 (thresholdCDF ν) h
  simp only [Nat.sub_zero,binomial_hit_rows] at v
  change bin Q m Z=0 ∧ bin Q m (fun j => (Z j-bin Q m Z)^2)=m*Q/(1-Q) at v
  change variance (fun w => Z (X w)) P=_
  rw [variance_eq_integral (X:=fun w => Z (X w)) ((measurable_of_countable Z).comp xm).aemeasurable,expect Z]
  exact (expect _).trans v.2

end GTAll.ERCenter
