import GTAll.PrescribedWindowIntervalClockLaw

namespace GTAll.Clocks
open MeasureTheory Finset GTAll.Rows

private theorem finite_clock_count_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (j : ℕ) (X : Ω → ℕ) (m : Measurable X) (h : ∀ x,X x≤j) (f : ℕ → ℝ) :
    Integrable (fun x => f (X x)) P := by
  apply (integrable_const (∑ k∈range (j+1),|f k|)).mono' ((measurable_of_countable f).comp m).aestronglyMeasurable
  exact .of_forall (fun x => by
    rw [Real.norm_eq_abs]
    exact single_le_sum (f:=fun k => |f k|) (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le (h x))))

/-- Exact two-time moments of the physical row count. The crossed term
retains the dependence between clocks in the window and clocks by time r. -/
theorem physical_two_time_factorial_moments (j : ℕ) {l r : ℝ} (ln : 0≤l) (lr : l≤r) :
    let P := Measure.pi (fun _ : Fin j => lifetime)
    let D (x : Fin j → ℝ) := (intervalRings l r x:ℝ)
    let Y (x : Fin j → ℝ) := (ringCount r x:ℝ)
    let δ := hitProb r-hitProb l
    (∫ x,(D x)^2 ∂P) = j*δ+(j:ℝ)*(j-1)*δ^2 ∧
    (∫ x,D x*(Y x-1) ∂P)=(j:ℝ)*(j-1)*δ*hitProb r := by
  intro P D Y δ
  let L (x : Fin j → ℝ) := (ringCount l x:ℝ)
  let fact (v : ℝ) := v*(v-1)
  let A (k : ℕ) := (k:ℝ)
  let B (k : ℕ) := fact (k:ℝ)
  have bounded (x : Fin j → ℝ) : intervalRings l r x≤j := (card_filter_le _ _).trans_eq (by simp)
  have intD (f : ℕ → ℝ) := finite_clock_count_integrable P j _ (interval_clock_count_measurable j l r) bounded f
  have aD : (∫ x,D x ∂P)=j*δ := by
    have h := interval_clock_payoff j ln lr A
    simpa only [A,zero_add] using h.trans (by simpa only [zero_add] using (factorial_payoffs δ j 0).1)
  have bD : (∫ x,fact (D x) ∂P)=(j:ℝ)*(j-1)*δ^2 := by
    have h := interval_clock_payoff j ln lr B
    exact h.trans (by simpa [B,fact] using (factorial_payoffs δ j 0).2)
  have bR (u : ℝ) (un : 0≤u) : (∫ x : Fin j → ℝ,fact (ringCount u x:ℝ) ∂P)=
      (j:ℝ)*(j-1)*(hitProb u)^2 := by
    exact (clock_payoff j un B).trans (by simpa [B,fact] using (factorial_payoffs (hitProb u) j 0).2)
  have sq (x : Fin j → ℝ) : (D x)^2=D x+fact (D x) := by dsimp only [fact]; ring
  have cross (x : Fin j → ℝ) : D x*(Y x-1)=(fact (Y x)-fact (L x)+fact (D x))/2 := by
    have h : L x+D x=Y x := by
      dsimp only [L,D,Y]; exact_mod_cast interval_ring_decomposition lr x
    rw [←h]; dsimp only [fact]; ring
  constructor
  · simp_rw [sq]
    rw [integral_add (intD A) (intD B),aD,bD]
  · simp_rw [cross]
    have ir : Integrable (fun x => fact (Y x)) P := clock_function_integrable j r B
    have il : Integrable (fun x => fact (L x)) P := clock_function_integrable j l B
    have id' : Integrable (fun x => fact (D x)) P := intD B
    rw [integral_div, integral_add (f := fun x => fact (Y x) - fact (L x)) (g := fun x => fact (D x)) (ir.sub il) id', integral_sub ir il]
    change ((∫ x : Fin j → ℝ,fact (ringCount r x) ∂P)-(∫ x : Fin j → ℝ,fact (ringCount l x) ∂P)+(∫ x,fact (D x) ∂P))/2=_
    rw [bR r (ln.trans lr),bR l ln,bD]
    dsimp only [δ]; ring

end GTAll.Clocks
