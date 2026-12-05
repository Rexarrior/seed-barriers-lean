import GTAll.AdaptiveTrace

namespace GTAll.Clocks

open MeasureTheory ProbabilityTheory

/-- Fixed-depth history, carrying the complete residual vector at the last
    observed pairing. Unobserved reserved clocks are never retained. -/
def ResidualTrace (z : ℕ) : ℕ → Type
  | 0 => Fin (endCount z) → ℝ
  | t+1 => Fin (endCount (z+t)+1) × (ℝ × ResidualTrace z t)

def residualTraceSpace (z : ℕ) : (t : ℕ) → MeasurableSpace (ResidualTrace z t)
  | 0 => inferInstanceAs (MeasurableSpace (Fin (endCount z) → ℝ))
  | t+1 => @Prod.instMeasurableSpace _ _ inferInstance (@Prod.instMeasurableSpace _ _ (inferInstanceAs (MeasurableSpace ℝ)) (residualTraceSpace z t))

instance (z t : ℕ) : MeasurableSpace (ResidualTrace z t) := residualTraceSpace z t

noncomputable def residualTraceLaw (z : ℕ) : (t : ℕ) → Measure (ResidualTrace z t)
  | 0 => clockProduct (endCount z)
  | t+1 => (choiceLaw (endCount (z+t))).prod ((gapLaw (endCount (z+t))).prod (residualTraceLaw z t))

noncomputable def observePrefix (z : ℕ) : (t : ℕ) → ReservationTree (z+t) →
    (Fin (endCount (z+t)) → ℝ) → ResidualTrace z t
  | 0,_,w => w
  | t+1,tree,w =>
    let step := winnerOutput tree.1 w
    (step.1,(step.2.1,observePrefix z t (tree.2 step.1) step.2.2))

/-- All measurable functions of the observed history have the product law;
    the terminal factor is the original independent array of the unreserved ends. -/
theorem prefix_residual_law (z t : ℕ) (tree : ReservationTree (z+t)) :
    MeasurePreserving (observePrefix z t tree) (clockProduct (endCount (z+t))) (residualTraceLaw z t) := by
  induction t with
  | zero => exact MeasurePreserving.id _
  | succ t ih =>
    let m := endCount (z+t)
    let r : Fin (m+2) := tree.1
    let more := fun (j : Fin (m+1)) (p : ℝ × (Fin m → ℝ)) => (p.1,observePrefix z t (tree.2 j) p.2)
    have law (j : Fin (m+1)) : MeasurePreserving (more j)
        ((gapLaw m).prod (clockProduct m)) ((gapLaw m).prod (residualTraceLaw z t)) :=
      (MeasurePreserving.id (gapLaw m)).prod (ih (tree.2 j))
    have jointly : Measurable (Function.uncurry more) := by
      have sw : Measurable (fun p : (ℝ × (Fin m → ℝ)) × Fin (m+1) => more p.2 p.1) :=
        measurable_from_prod_countable (fun j => (law j).measurable)
      exact sw.comp measurable_swap
    have recursive := (MeasurePreserving.id (choiceLaw m)).skew_product jointly
      (Filter.Eventually.of_forall (fun j => (law j).map_eq))
    exact recursive.comp (adaptive_step r)

end GTAll.Clocks
