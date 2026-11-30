import GTAll.QuenchedOriginalPrefixPhase
import GTAll.QuenchedObservedCenterCancellation
import GTAll.QuenchedPrefixObservation
namespace GTAll.ERCenter
open Set ProbabilityTheory MeasureTheory Filter Topology Real GTAll.Rows GTAll.Marks GTAll.Clocks GTAll.Quenched GTAll.GaussianLimit
local instance observedHitSeedSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance observedHitSeedDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
local instance observedHitOrderSpace {n : ℕ} : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance observedHitOrderDiscrete {n : ℕ} : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-- The physical center displacement follows from conditional first-prefix
cuts around the selected center. The annealed prefix law, its phase, the
identity of the observation variables and the cancellation are proved here.
The conditional cut statement is the separately identified remaining input. -/
theorem selected_center_displacement_from_prefix_cuts {d : ℕ → ℝ} (c q₀ L B κ : ℝ) (cp : 0<c) (qp : 0<q₀)
    (kp : 0<κ) (kq : κ<q₀) (large : 1+16*c/q₀<L/2) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q₀≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) :
    let g n := thresholdCDF (ν n)
    let k (n : ℕ) := firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n))
    let C (n : ℕ) := height n (d n/n) (g n) (k n)
    let w (n : ℕ) := sqrt (n/((ν n).real {2}*d n^3))
    let P n := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure.prod
      ((Measure.pi (fun _ : Fin n => ν n)).prod (Measure.pi (fun _ : Address n (Fin n) => μ n)))
    let obs n := fun z : Equiv.Perm (Fin n) × ReferenceInput n => prefixObservation z.2
    let U n := fun z : Equiv.Perm (Fin n) × ReferenceInput n =>
      ((firstPrefixHit (graph z.2.2) z.2.1 z.1 ⌈κ*n⌉₊:ℝ)-prefixObservedCenter c (d n) ((ν n).real {2}) B (obs n z))/w n
    letI (n : ℕ) : IsProbabilityMeasure (P n) := by
      change IsProbabilityMeasure ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure.prod (referenceEnvironmentLaw ν μ n))
      infer_instance
    let D n := (P n).map (obs n)
    letI (n : ℕ) : IsProbabilityMeasure (D n) := isProbabilityMeasure_map (measurable_of_countable (obs n)).aemeasurable
    (∀ s : ℝ,Tendsto (fun i : Sigma PrefixObservation => (condDistrib (U i.1) (obs i.1) (P i.1) i.2).real (Iic s))
      (environmentFilter D) (𝓝 (standardCDF (s/sqrt c)))) →
    ∀ ε>0,Tendsto (fun n => (referenceEnvironmentLaw ν μ n).real {z |
      ε≤|((selectedCenter (projectedCoefficients c (d n) ((ν n).real {2}) ⟨n,z⟩) n (d n) B).1-C n)/w n|}) atTop (𝓝 0) := by
  intro g k C w P obs U D cuts ε ep
  letI (n : ℕ) : IsProbabilityMeasure (P n) := by
    change IsProbabilityMeasure ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure.prod (referenceEnvironmentLaw ν μ n))
    infer_instance
  letI (n : ℕ) : IsProbabilityMeasure (D n) := isProbabilityMeasure_map (measurable_of_countable (obs n)).aemeasurable
  let V n := fun o : PrefixObservation n => (prefixObservedCenter c (d n) ((ν n).real {2}) B o-C n)/w n
  let Q := gaussianReal 0 ⟨c,cp.le⟩
  have targetCut (x : ℝ) : Q.real (Iic x)=standardCDF (x/sqrt c) := by
    have scale : (gaussianReal 0 1).map (fun y : ℝ => sqrt c*y)=Q := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext; simp [sq_sqrt cp.le]
    rw [←scale,map_measureReal_apply (show Measurable (fun y : ℝ => sqrt c*y) by fun_prop) measurableSet_Iic]
    apply congrArg (gaussianReal 0 1).real
    ext y
    change sqrt c*y≤x ↔ y≤x/sqrt c
    rw [le_div_iff₀ (sqrt_pos.mpr cp),mul_comm]
  have nz (t : ℝ) : charFun Q t≠0 := by dsimp only [Q]; rw [charFun_gaussianReal]; exact Complex.exp_ne_zero _
  have annealed := original_deterministic_center_prefix_phase c q₀ L κ cp qp kp kq large pos lower upper ν μ atoms edge
  have total (t : ℝ) : Tendsto (fun n => charFun ((P n).map (fun z => V n (obs n z)+U n z)) t) atTop (𝓝 (charFun Q t)) := by
    have sum (n : ℕ) : (fun z => V n (obs n z)+U n z)=fun z =>
        ((firstPrefixHit (graph z.2.2) z.2.1 z.1 ⌈κ*n⌉₊:ℝ)-C n)/w n := by
      funext z; dsimp only [V,U]; ring
    have normal : charFun Q t=Complex.exp (-((c*t^2:ℝ):ℂ)/2) := by
      dsimp only [Q]; rw [charFun_gaussianReal]; congr 1; push_cast; ring
    simp only [sum,normal]
    exact annealed t
  have same := original_observed_center_from_cuts P obs U V (fun _ => measurable_of_countable _)
    (fun _ => measurable_of_countable _) Q nz (fun x => by rw [targetCut]; exact cuts x) total ε ep
  apply same.congr'
  refine .of_forall (fun n => ?_)
  let G := {z : ReferenceInput n | ε≤|((selectedCenter (projectedCoefficients c (d n) ((ν n).real {2}) ⟨n,z⟩) n (d n) B).1-C n)/w n|}
  have proj : {z | ε≤|V n (obs n z)|}=(Set.univ : Set (Equiv.Perm (Fin n))) ×ˢ G := by
    ext z; simp only [V,obs,prefix_observed_center_exact,G,Set.mem_prod,Set.mem_univ,true_and,Set.mem_setOf_eq]
  change (P n).real {z | ε≤|V n (obs n z)|}=(referenceEnvironmentLaw ν μ n).real G
  rw [proj]
  simp only [P,referenceEnvironmentLaw,measureReal_prod_prod,measureReal_univ_eq_one,one_mul]
end GTAll.ERCenter
