import GTAll.PrescribedBrownianResidualGraphAtCut
import GTAll.PrescribedBrownianGraphAtComparison
import GTAll.PrescribedBrownianWindow
namespace GTAll.Prescribed
open Set Filter Topology Real MeasureTheory GTAll.ERCenter GTAll.GraphPorts
attribute [local instance] fullBrownianSeedMeas fullBrownianSeedDiscrete

/-- Both targets concern the very same labelled graphical list. In a
bounded signed-slope window their true probabilities agree uniformly for
all budgets up to any fixed multiple of the Brownian seed scale. -/
theorem original_residual_gap_on_bounded_heights (c C q β κ : ℝ) (cp : 0<c) (qp : 0<q)
    (βp : 0<β) (βq : β<q) (βhalf : β<1/2) (κp : 0<κ) (κq : κ<q)
    (target : ℕ → ℕ) (tol : ℕ → ℝ) (j : ∀ n,Fin n → ℕ) (graph : ∀ n,listGraphical (j n)) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧ ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    (precision : Tendsto (fun n : ℕ => (n:ℝ)*(tol n)^2/(d n)^2) atTop atTop)
    (room : ∀ᶠ n : ℕ in atTop,0<tol n ∧ ⌈κ*n⌉₊≤target n ∧
      target n≤⌈(n:ℝ)-n*binomialDeficiency (j n) β (ν n)-n*tol n⌉₊)
    (sparse : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0)) :
    let g n := thresholdCDF (ν n)
    let U (n : ℕ) := brownianSeedUnit n (K (j n) (d n) (g n))
    ∀ H,(∀ᶠ n in atTop,|b (j n) (d n) (g n)*U n|≤H) → ∀ X,∀ ε>0,∀ᶠ n : ℕ in atTop,
      ∀ a : Fin (n+1),(a.val:ℝ)≤X*U n →
       |listIgnitionProbability (j n) (graph n) (ν n) (target n) a-
         listIgnitionProbability (j n) (graph n) (ν n) ⌈κ*n⌉₊ a|<ε := by
  intro g U H bounded X ε ep
  let k n := listPairCount (j n) (graph n)
  let idx n := listPortIndex (j n) (graph n)
  let Gr (n : ℕ) := DegreeGraphs (fun e => (idx n e).1)
  letI (n : ℕ) : Fintype (Gr n) := Fintype.ofFinite _
  letI (n : ℕ) : Nonempty (Gr n) := (list_port_graphs_exact (j n) (graph n)).2
  letI (n : ℕ) : MeasurableSpace (Gr n) := ⊤
  letI (n : ℕ) : DiscreteMeasurableSpace (Gr n) := ⟨fun _ => trivial⟩
  have βu := βhalf.trans (by norm_num : (1/2:ℝ)<1)
  have near := brownian_residual_graph_at_comparison_time c C q β κ cp qp βp βq βu κp target tol j d ν dg
    k idx degrees atoms precision room sparse H bounded X (ε/2) (half_pos ep)
  have far := original_brownian_graph_at_comparison_time c C q β κ cp qp βp βq βu κp κq j d ν dg
    k idx degrees atoms sparse H bounded X (ε/2) (half_pos ep)
  filter_upwards [near,far] with n left right
  intro a ha
  have l := left a ha
  have r := right a ha
  dsimp only at r l
  rw [abs_sub_comm] at r
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add l r).trans_eq (add_halves ε))
end GTAll.Prescribed
