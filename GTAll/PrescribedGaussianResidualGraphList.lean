import GTAll.PrescribedGaussianResidualTarget
import GTAll.PrescribedGaussianDegreeList
namespace GTAll.Prescribed
open MeasureTheory Filter Topology Real Set GTAll.GraphPorts GTAll.Clocks GTAll.ClockMargins GTAll.GaussianLimit GTAll.ERCenter
local instance residualListSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance residualListSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- The actual graph-list probability for a moving target between a
macroscopic lower bound and the original residual count ceiling. -/
theorem gaussian_residual_window_for_graphical_lists (c C q β κ : ℝ) (cp : 0<c) (qp : 0<q)
    (βp : 0<β) (βq : β<q) (βhalf : β<1/2) (κp : 0<κ) (target : ℕ → ℕ) (e : ℕ → ℝ)
    (j : ∀ n,Fin n → ℕ) (graph : ∀ n,listGraphical (j n)) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧ ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    (precision : Tendsto (fun n : ℕ => (n:ℝ)*(e n)^2/(d n)^2) atTop atTop)
    (room : ∀ᶠ n : ℕ in atTop,0<e n ∧ ⌈κ*n⌉₊≤target n ∧
      target n≤⌈(n:ℝ)-n*binomialDeficiency (j n) β (ν n)-n*e n⌉₊) :
    let F n := response (j n) (d n) (thresholdCDF (ν n))
    let B n := b (j n) (d n) (thresholdCDF (ν n))
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let α n := sSup (GTAll.barrier (F n) '' Icc 0 β)
    let w (n : ℕ) := sqrt (n*(B n/A n))
    (∀ᶠ n in atTop,0<B n) → Tendsto (fun n : ℕ => n*(B n)^3/A n) atTop atTop →
    ∀ ε>0,∀ᶠ n in atTop,∀ a : Fin (n+1),
      |listIgnitionProbability (j n) (graph n) (ν n) (target n) a - standardCDF (((a.val:ℝ)-n*α n)/w n)|<ε := by
  classical
  intro F B A α w bp strong
  have βu : β<1 := βhalf.trans (by norm_num)
  let good (n : ℕ) (z : ℝ) := z∈Icc 0 β ∧ ∀ y∈Icc 0 β,GTAll.barrier (F n) y≤GTAll.barrier (F n) z
  let z (n : ℕ) := if e : ∃ z,good n z then e.choose else 0
  obtain ⟨_,_,_,_,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq βu
  have present : ∀ᶠ n in atTop,good n (z n) := by
    filter_upwards [dg.eventually model,degrees,atoms,eventually_gt_atTop (0:ℕ)] with n inputs deg law nz
    have ex : ∃ y,good n y := (inputs n nz (j n) deg.1 deg.2.1 deg.2.2 (ν n) law.1 law.2.1 law.2.2).2.2.2.1
    simpa only [z,dif_pos ex] using ex.choose_spec
  let Gr (n : ℕ) := DegreeGraphs (fun e => (listPortIndex (j n) (graph n) e).1)
  letI (n : ℕ) : Fintype (Gr n) := Fintype.ofFinite _
  letI (n : ℕ) : Nonempty (Gr n) := (list_port_graphs_exact (j n) (graph n)).2
  letI (n : ℕ) : MeasurableSpace (Gr n) := ⊤
  letI (n : ℕ) : DiscreteMeasurableSpace (Gr n) := ⟨fun _ => trivial⟩
  have window := gaussian_window_up_to_residual_target c C q β κ cp qp βp βq βu κp target e j d z ν dg
    (fun n => listPairCount (j n) (graph n)) (fun n => listPortIndex (j n) (graph n)) degrees atoms precision room present bp strong
  intro ε ep
  filter_upwards [present,window ε ep] with n mz bound
  have attained : α n=GTAll.barrier (F n) (z n) := IsGreatest.csSup_eq
    ⟨⟨z n,mz.1,rfl⟩,fun _ ⟨u,hu,eq⟩ => eq ▸ mz.2 u hu⟩
  intro a
  rw [attained]
  exact bound a
end GTAll.Prescribed
