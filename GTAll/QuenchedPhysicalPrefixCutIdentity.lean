import GTAll.QuenchedPhysicalFrozenPrefix
import GTAll.QuenchedObservedAtomSupport
import GTAll.ReferenceObservedPrefixCoordinates
namespace GTAll.ERCenter
open Finset Set MeasureTheory ProbabilityTheory Filter Topology Real GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Service
open scoped Classical
local instance cutSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance cutSeedDisc (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
local instance cutPermSpace (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance cutPermDisc (n : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-- The CDF that appears in center matching and the actual conditional
terminal event at the rounded observed budget agree eventually in the
environment filter. Positivity of the observation and admissibility of
the untruncated integer budget are derived from the printed assumptions. -/
theorem original_observed_cut_agrees_with_terminal {d : ℕ → ℝ} {c qmin B : ℝ} (y : ℝ)
    (cp : 0<c) (qp : 0<qmin) (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ qmin≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) (target : ℕ → ℕ) :
    let env := referenceEnvironmentLaw ν μ
    let perm (n : ℕ) := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
    let P n := (perm n).prod (env n)
    let q n := (ν n).real {2}
    let K n := @prefixObservedCenter n c (d n) (q n) B
    let w (n : ℕ) := sqrt (n/(q n*(d n)^3))
    let obs (n : ℕ) (z : Equiv.Perm (Fin n) × ReferenceInput n) := prefixObservation z.2
    let hit n (z : Equiv.Perm (Fin n) × ReferenceInput n) := ((firstPrefixHit (graph z.2.2) z.2.1 z.1 (target n):ℝ)-K n (obs n z))/w n
    let a (i : EnvironmentPoint) := min ⌊K i.1 (prefixObservation i.2)+y*w i.1⌋₊ i.1
    let σ (i : EnvironmentPoint) := seeds (V:=Fin i.1) (a i) (by simpa only [Fintype.card_fin] using min_le_right _ i.1)
    let H (i : EnvironmentPoint) := (graph i.2.2).induce {v | i.2.1 v=1}
    let cells (i : EnvironmentPoint) := randomEdges (univ.filter (fun v => 2 ≤ i.2.1 v))
    let Q (i : EnvironmentPoint) := Measure.pi (fun _ : ↥(cells i) => μ i.1)
    ∀ᶠ i : EnvironmentPoint in environmentFilter env,
      (condDistrib (hit i.1) (obs i.1) (P i.1) (prefixObservation i.2)).real (Iic y)=
        ((σ i).prod (Q i)).real {z | target i.1≤(closure (graphFromObservation i.2.1 (H i) z.2) i.2.1 z.1).card} := by
  intro env perm P q K w obs hit a σ H cells Q
  let l := environmentFilter env
  have room := (observed_shifted_prefix_coordinates y cp qp Bp largeB pos lower upper ν μ
    (atoms.mono fun _ h => h.2.1) edge (atoms.mono fun _ h => h.2.2)).1
  have supported : ∀ᶠ i : EnvironmentPoint in l,(∀ v,0 < i.2.1 v) ∧ ((P i.1).map (obs i.1)) {prefixObservation i.2}≠0 := by
    change Tendsto _ atTop (𝓝 0)
    apply tendsto_const_nhds.congr'
    filter_upwards [atoms] with n h
    exact (congrArg ENNReal.toReal (ae_iff.mp (original_prefix_observation_supported (n:=n) (ν n) (μ n) h.1))).symm
  have idx := environment_index_tendsto env
  filter_upwards [room,supported,idx.eventually pos,idx.eventually atoms,idx.eventually_gt_atTop 0] with i ok supp dp label nz
  have wp : 0<w i.1 := sqrt_pos.mpr (div_pos (by exact_mod_cast nz) (mul_pos (qp.trans_le label.2.2) (pow_pos dp 3)))
  have lo : 0≤K i.1 (prefixObservation i.2)+y*w i.1 := by simpa only [K,prefix_observed_center_exact] using ok.1
  have legal : ⌊K i.1 (prefixObservation i.2)+y*w i.1⌋₊ ≤ i.1 := by simpa only [K,prefix_observed_center_exact] using ok.2
  have exactCut := selected_prefix_cdf_on_frozen_graph (ν i.1) (μ i.1) (target i.1) (K i.1) (w i.1) y wp
    i.2.1 supp.1 (H i) lo legal supp.2
  simpa only [σ,a,min_eq_left legal] using exactCut
end GTAll.ERCenter
