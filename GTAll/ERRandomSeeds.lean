import GTAll.ERMarkedVariance

namespace GTAll.ERCenter

open MeasureTheory ProbabilityTheory GTAll.Marks GTAll.Rows

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An independent random seed set of any law concentrated on size a gives the same
    count distribution, also past extinction. The seed law can be taken uniform. -/
theorem random_seed_count [MeasurableSpace (Finset V)] [DiscreteMeasurableSpace (Finset V)]
    (n t a : ℕ) (θ : Measure (Finset V)) [IsProbabilityMeasure θ]
    (ha : ∀ᵐ S ∂θ,S.card=a) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
    let X := fun w : ((V → ℕ) × Innovations n V) × Finset V =>
      lastingCount w.2 w.1.1 (fullTape w.2 w.1.1 w.1.2) t
    Measurable X ∧ (P.prod θ).map X=binomLaw (Fin (Fintype.card V-a)) (hitLaw t t ν μ) := by
  classical
  let W := (V → ℕ) × Innovations n V
  let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
  let X (w : W × Finset V) := lastingCount w.2 w.1.1 (fullTape w.2 w.1.1 w.1.2) t
  let b := hitLaw t t ν μ
  haveI : IsProbabilityMeasure b := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have ms (S : Finset V) : Measurable (fun w : W => X (w,S)) := by
    have mf : Measurable (fun w : W => (w.1,prefixTape t (fullTape S w.1 w.2))) :=
      measurable_fst.prodMk ((prefix_measurable t).comp (fullTape_measurable S))
    exact (measurable_of_countable (fun w : (V → ℕ) × (Cell t V → Bool) => nonseedCount S w.1 w.2 t)).comp mf
  have mx : Measurable X := measurable_from_prod_countable ms
  refine ⟨mx,Measure.ext_of_singleton (fun k => ?_)⟩
  rw [Measure.map_apply mx (measurableSet_singleton _),Measure.prod_apply_symm (mx (measurableSet_singleton _))]
  change (∫⁻ S, P {w | X (w,S)=k} ∂θ)=_
  calc
    _ = ∫⁻ _S, binomLaw (Fin (Fintype.card V-a)) b {k} ∂θ := by
      apply lintegral_congr_ae
      filter_upwards [ha] with S card
      have eq := congrArg (fun m : Measure ℕ => m {k}) (full_count_law (n:=n) S ν μ t)
      change (P.map (fun w => X (w,S))) {k}=binomLaw {v : V // v∉S} b {k} at eq
      rw [Measure.map_apply (ms S) (measurableSet_singleton _)] at eq
      change P {w | X (w,S)=k}=_ at eq
      rw [eq,binomial_mass,binomial_mass,Fintype.card_fin,Fintype.card_subtype_compl]
      simp [card]
    _ = _ := by rw [lintegral_const,measure_univ,mul_one]

theorem random_seed_variance [MeasurableSpace (Finset V)] [DiscreteMeasurableSpace (Finset V)]
    (n t a : ℕ) (θ : Measure (Finset V)) [IsProbabilityMeasure θ]
    (ha : ∀ᵐ S ∂θ,S.card=a) (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (h : bin (μ.real {true}) t (thresholdCDF ν)≠1) :
    let m := Fintype.card V-a
    let Q := bin (μ.real {true}) t (thresholdCDF ν)
    let P := ((Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)).prod θ
    let X := fun w : ((V → ℕ) × Innovations n V) × Finset V =>
      (lastingCount w.2 w.1.1 (fullTape w.2 w.1.1 w.1.2) t : ℝ)
    variance (fun w => (X w-m*Q)/(1-Q)) P=m*Q/(1-Q) := by
  classical
  let m := Fintype.card V-a
  let b := hitLaw t t ν μ
  let Q := bin (μ.real {true}) t (thresholdCDF ν)
  let P := ((Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)).prod θ
  let X (w : ((V → ℕ) × Innovations n V) × Finset V) := lastingCount w.2 w.1.1 (fullTape w.2 w.1.1 w.1.2) t
  let Z (j : ℕ) := ((j:ℝ)-m*Q)/(1-Q)
  haveI : IsProbabilityMeasure b := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  obtain ⟨mx,law⟩ := random_seed_count n t a θ ha ν μ
  change Measurable X at mx
  change P.map X=binomLaw (Fin m) b at law
  have ex (f : ℕ → ℝ) : ∫ w,f (X w) ∂P=bin Q m f := by
    rw [← integral_map mx.aemeasurable (measurable_of_countable f).aestronglyMeasurable,law,binomial_integral,
      Fintype.card_fin,show b.real {true}=Q from threshold_crossing_real t ν μ]
  have v := seed_variance (μ.real {true}) t m 0 (thresholdCDF ν) h
  simp only [Nat.sub_zero,binomial_hit_rows] at v
  change bin Q m Z=0 ∧ bin Q m (fun j => (Z j-bin Q m Z)^2)=m*Q/(1-Q) at v
  change variance (fun w => Z (X w)) P=_
  rw [variance_eq_integral (X:=fun w => Z (X w)) ((measurable_of_countable Z).comp mx).aemeasurable,ex Z]
  exact (ex _).trans v.2

end GTAll.ERCenter
