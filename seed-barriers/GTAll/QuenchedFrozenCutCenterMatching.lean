import GTAll.QuenchedPhysicalPrefixCutIdentity
import GTAll.QuenchedOriginalObservedCenter
namespace GTAll.ERCenter
open Finset Set MeasureTheory ProbabilityTheory Filter Topology Real GTAll.Quenched GTAll.Marks GTAll.Service GTAll.Rows GTAll.GaussianLimit GTAll.Clocks
open scoped Classical
attribute [local instance] cutSeedSpace cutSeedDisc cutPermSpace cutPermDisc
set_option maxHeartbeats 1200000

/-- The actual terminal probability at the rounded observed center:
only the exact seed and the unobserved original edge bits are sampled. -/
noncomputable def observedCutTerminal {n : ℕ} (z : ReferenceInput n)
    (c d q B y : ℝ) (μ : Measure Bool) [IsProbabilityMeasure μ] (target : ℕ) : ℝ :=
  let k := min ⌊prefixObservedCenter c d q B (prefixObservation z)+y*sqrt (n/(q*d^3))⌋₊ n
  let σ := seeds (V:=Fin n) k (by simpa only [Fintype.card_fin] using min_le_right _ n)
  let H := (graph z.2).induce {v | z.1 v=1}
  let I := randomEdges (univ.filter (fun i => 2≤z.1 i))
  let Q := Measure.pi (fun _ : ↥I => μ)
  (σ.prod Q).real {p | target≤(closure (graphFromObservation z.1 H p.2) z.1 p.1).card}

/-- The displacement of the true observed center from the integer annealed
center follows from the Gaussian cut limit of the actual frozen graph.
All original-law disintegration and CDF pushforward steps are included.
Only the indicated physical terminal limit remains as input. -/
theorem original_center_matching_from_frozen_terminal {d : ℕ → ℝ} (c qmin L B κ : ℝ)
    (cp : 0<c) (qp : 0<qmin) (kp : 0<κ) (kq : κ<qmin)
    (large : 1+16*c/qmin<L/2) (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ qmin≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) :
    let q n := (ν n).real {2}
    let w (n : ℕ) := sqrt (n/(q n*(d n)^3))
    let g n := thresholdCDF (ν n)
    let C (n : ℕ) := height n (d n/n) (g n) (firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n)))
    let env := referenceEnvironmentLaw ν μ
    (∀ y : ℝ,Tendsto (fun i : EnvironmentPoint =>
      observedCutTerminal i.2 c (d i.1) (q i.1) B y (μ i.1) ⌈κ*i.1⌉₊)
      (environmentFilter env) (𝓝 (standardCDF (y/sqrt c)))) →
    ∀ ε>0,Tendsto (fun n => (env n).real {z | ε≤|((selectedCenter (projectedCoefficients c (d n) (q n) ⟨n,z⟩) n (d n) B).1-C n)/w n|}) atTop (𝓝 0) := by
  intro q w g C env physical
  apply selected_center_displacement_from_prefix_cuts c qmin L B κ cp qp kp kq large pos lower upper ν μ atoms edge
  intro y
  let U (n : ℕ) := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
  let P n := (U n).prod (env n)
  let obs (n : ℕ) (x : Equiv.Perm (Fin n) × ReferenceInput n) := prefixObservation x.2
  let hit (n : ℕ) (x : Equiv.Perm (Fin n) × ReferenceInput n) :=
    ((firstPrefixHit (graph x.2.2) x.2.1 x.1 ⌈κ*n⌉₊:ℝ)-prefixObservedCenter c (d n) (q n) B (obs n x))/w n
  let cut (n : ℕ) (o : PrefixObservation n) := (condDistrib (hit n) (obs n) (P n) o).real (Iic y)
  let D n := (P n).map (obs n)
  letI (n : ℕ) : IsProbabilityMeasure (D n) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have pull : Tendsto (fun i : EnvironmentPoint => cut i.1 (prefixObservation i.2)) (environmentFilter env) (𝓝 (standardCDF (y/sqrt c))) :=
    (physical y).congr' ((original_observed_cut_agrees_with_terminal y cp qp Bp largeB pos lower upper ν μ atoms edge
      (fun n => ⌈κ*n⌉₊)).mono (fun _ h => h.symm))
  change Tendsto (fun i : Sigma PrefixObservation => cut i.1 i.2) (environmentFilter D) _
  apply (environment_limit_iff D _ _).mpr
  intro ε ep
  apply ((environment_limit_iff env _ _).mp pull ε ep).congr'
  apply Eventually.of_forall
  intro n
  let A := {o : PrefixObservation n | ε≤|cut n o-standardCDF (y/sqrt c)|}
  have marginal : D n=(env n).map prefixObservation := by
    change ((U n).prod (env n)).map (prefixObservation ∘ Prod.snd)=_
    rw [←Measure.map_map (measurable_of_countable _) measurable_snd,Measure.map_snd_prod,measure_univ,one_smul]
  change (env n).real (prefixObservation ⁻¹' A)=(D n).real A
  rw [marginal,map_measureReal_apply (measurable_of_countable _) A.to_countable.measurableSet]
end GTAll.ERCenter
