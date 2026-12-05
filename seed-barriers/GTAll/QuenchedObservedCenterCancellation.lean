import GTAll.QuenchedConditionalShiftLaw
namespace GTAll.Quenched
open Set MeasureTheory ProbabilityTheory Filter Topology GTAll.GaussianLimit

/-- A center observable in the original environment converges in probability
to the annealed center when its conditional hit-budget cuts have the
specified continuous limit and the original total phase has that limit.
Both conditional kernels are fixed by the original joint measure. -/
theorem original_observed_center_from_cuts {Ω E : ℕ → Type*} [∀ n,MeasurableSpace (Ω n)]
    [∀ n,Countable (E n)] [∀ n,MeasurableSpace (E n)] [∀ n,MeasurableSingletonClass (E n)]
    (P : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (P n)] (X : ∀ n,Ω n → E n)
    (U : ∀ n,Ω n → ℝ) (V : ∀ n,E n → ℝ) (xm : ∀ n,Measurable (X n)) (um : ∀ n,Measurable (U n))
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (nz : ∀ t : ℝ,charFun Q t≠0)
    (cdf : ∀ s : ℝ,Tendsto (fun i : Sigma E => (condDistrib (U i.1) (X i.1) (P i.1) i.2).real (Iic s))
      (@environmentFilter E _ (fun n => (P n).map (X n)) (fun n => isProbabilityMeasure_map (xm n).aemeasurable)) (𝓝 (Q.real (Iic s))))
    (total : ∀ t : ℝ,Tendsto (fun n => charFun ((P n).map (fun ω => V n (X n ω)+U n ω)) t) atTop (𝓝 (charFun Q t)))
    (ε : ℝ) (ep : 0<ε) : Tendsto (fun n => (P n).real {ω | ε≤|V n (X n ω)|}) atTop (𝓝 0) := by
  let D n := (P n).map (X n)
  let K n := condDistrib (U n) (X n) (P n)
  letI (n : ℕ) : IsProbabilityMeasure (D n) := isProbabilityMeasure_map (xm n).aemeasurable
  have cond := conditional_phase_from_physical_cuts D (fun n e => K n e) Q cdf
  have actual (t : ℝ) := (total t).congr' (Eventually.of_forall (fun n =>
    observed_shift_phase (P n) (X n) (U n) (V n) (xm n) (um n) (measurable_of_countable _) t))
  have lim := conditional_center_cancellation D V (fun _ => measurable_of_countable _)
    (fun n e => K n e) (fun _ _ => measurable_of_countable _) (charFun Q) nz cond actual ε ep
  apply lim.congr'
  exact .of_forall (fun n => map_measureReal_apply (xm n) (show MeasurableSet {e : E n | ε≤|V n e|} from Set.Countable.measurableSet (Set.to_countable _)))
end GTAll.Quenched
