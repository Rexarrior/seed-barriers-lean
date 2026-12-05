import GTAll.PrescribedRegularNearFullComparison
import GTAll.PrescribedRegularGraphPresentation
namespace GTAll.Prescribed
open Set Finset Filter Topology MeasureTheory Real GTAll.GraphPorts GTAll.ClockMargins GTAll.Clocks
open Classical
attribute [local instance] listWindowSeedSpace listWindowSeedDiscrete

/-- Uniformly over every legal exact budget, the original regular-list
probabilities of full and near-full closure agree asymptotically. The
graph exceptional event and threshold tail are each paid only once. -/
theorem regular_full_near_full_uniform (D : ℕ → ℕ) (graph : ∀ n,listGraphical (fun _ : Fin n => D n))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (r : ℕ → ℝ) (ε : ℝ)
    (ep : 0<ε) (eu : ε<1) (dg : Tendsto (fun n => (D n:ℝ)) atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (D n:ℝ)^2/n) atTop (𝓝 0))
    (rn : ∀ᶠ n in atTop,0≤r n) (small : Tendsto (fun n : ℕ => r n/n) atTop (𝓝 0))
    (tail : Tendsto (fun n : ℕ => n*(ν n).real (Ioi ⌊(1-ε)*(D n:ℝ)⌋₊)) atTop (𝓝 0)) :
    ∀ u>0,∀ᶠ n : ℕ in atTop,∀ a : Fin (n+1),
      |listIgnitionProbability (fun _ : Fin n => D n) (graph n) (ν n) n a-
        listIgnitionProbability (fun _ : Fin n => D n) (graph n) (ν n) ⌈(n:ℝ)-r n⌉₊ a|<u := by
  let Gr (n : ℕ) := DegreeGraphs (Prod.fst : Fin n × Fin (D n) → Fin n)
  letI (n : ℕ) : Fintype (Gr n) := Fintype.ofFinite _
  letI (n : ℕ) : Nonempty (Gr n) :=
    (list_port_graphs_exact (fun _ : Fin n => D n) (graph n)).2.map (regularGraphPresentation (graph n))
  letI (n : ℕ) : MeasurableSpace (Gr n) := ⊤
  letI (n : ℕ) : DiscreteMeasurableSpace (Gr n) := ⟨fun _ => trivial⟩
  let Q n := (PMF.uniformOfFintype (Gr n)).toMeasure
  let cap (n : ℕ) := ⌊(1-ε)*(D n:ℝ)⌋₊
  let bad n := {G : Gr n | ∃ h : Fin n → ℕ,(∀ x,h x≤cap n) ∧ ∃ S : Finset (Fin n),
    (GTAll.closure G.val h S)ᶜ.Nonempty ∧ ((GTAll.closure G.val h S)ᶜ.card:ℝ)≤r n}
  have price := (original_uniform_regular_no_small_residual D r ε ep eu dg sparse small).2
  have lim : Tendsto (fun n : ℕ => n*(ν n).real (Ioi (cap n))+(Q n).real (bad n)) atTop (𝓝 0) := by simpa only [add_zero] using tail.add price
  intro u up
  filter_upwards [lim.eventually (gt_mem_nhds up),rn] with n bound non
  intro a
  let σ := seeds (V:=Fin n) a.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt)
  let R := Measure.pi (fun _ : Fin n => ν n)
  let P := (σ.prod R).prod (Q n)
  let T (w : (Finset (Fin n) × (Fin n → ℕ)) × Gr n) := GTAll.closure w.2.val w.1.2 w.1.1
  have full : {w | n≤(T w).card}={w | (T w).card=n} := by
    ext w
    exact ⟨fun l => le_antisymm (by simpa only [Fintype.card_fin] using card_le_univ (T w)) l,fun eq => eq.ge⟩
  have cut := original_regular_near_full_gap n (D n) (cap n) (r n) non (ν n) σ
  rw [list_regular_ignition_on_cartesian_graph (graph n) (ν n) a n,list_regular_ignition_on_cartesian_graph (graph n) (ν n) a ⌈(n:ℝ)-r n⌉₊]
  change |P.real {w | n≤(T w).card}-P.real {w | ⌈(n:ℝ)-r n⌉₊≤(T w).card}|<u
  rw [full,abs_sub_comm,abs_of_nonneg cut.1]
  exact cut.2.trans_lt bound
end GTAll.Prescribed
