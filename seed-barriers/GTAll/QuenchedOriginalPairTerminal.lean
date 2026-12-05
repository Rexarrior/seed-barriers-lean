import GTAll.QuenchedUnpaddedTerminalLaw
import GTAll.QuenchedFiniteClosurePresentation
namespace GTAll.ERCenter
open MeasureTheory GTAll.Marks GTAll.Quenched GTAll.Clocks
open Classical

/-- The conditional terminal statistic is invariant under the presented
decision procedure for adjacency on the same original simple graph. -/
theorem conditional_terminal_adj_presentation {n : ℕ} (k : Fin (n+1)) (h : ℕ)
    (G : SimpleGraph (Fin n)) (a b : DecidableRel G.Adj) (r : Fin n → ℕ) :
    @conditionalTerminal n k h G a r=@conditionalTerminal n k h G b r := by
  cases Subsingleton.elim a b
  rfl

/-- Padded marks and strict unordered pairs give exactly the same mean square
of the seed-only conditional terminal probability for every finite budget. -/
theorem actual_conditional_pair_mse {n : ℕ} (k : Fin (n+1)) (h : ℕ) (q : ℝ)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let P := Measure.pi (fun _ : Fin n => ν)
    let Q := Measure.pi (fun _ : Address n (Fin n) => μ)
    let Q₀ := Measure.pi (fun _ : PairIndex (Fin n) => μ)
    (∫ z,(conditionalTerminal k h (graph z.2) z.1-q)^2 ∂P.prod Q)=
      ∫ z,(conditionalTerminal k h (graphOfPairs z.2) z.1-q)^2 ∂P.prod Q₀ := by
  intro P Q Q₀
  let F (r : Fin n → ℕ) (G : SimpleGraph (Fin n)) :=
    (@conditionalTerminal n k h G (fun _ _ => Classical.propDecidable _) r-q)^2
  have row := original_threshold_graph_unpadded_integral ν μ F
  calc
    _ = ∫ z,F z.1 (graph z.2) ∂P.prod Q := by
      apply integral_congr_ae
      refine .of_forall (fun z => ?_)
      exact congrArg (fun y : ℝ => (y-q)^2) (conditional_terminal_adj_presentation _ _ _ _ _ _)
    _ = ∫ z,F z.1 (graphOfPairs z.2) ∂P.prod Q₀ := row
    _ = _ := by
      apply integral_congr_ae
      refine .of_forall (fun z => ?_)
      exact congrArg (fun y : ℝ => (y-q)^2) (conditional_terminal_adj_presentation _ _ _ _ _ _)
end GTAll.ERCenter
