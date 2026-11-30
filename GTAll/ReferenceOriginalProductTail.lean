import GTAll.ReferencePhysicalProductCLT
import GTAll.ReferenceAverageOrder
import GTAll.ReferencePhysicalGoodEvent

namespace GTAll.Quenched
open MeasureTheory Filter Finset Set Topology Real GTAll.Marks GTAll.SeedCoupling GTAll.ERCenter GTAll.GaussianLimit
open GTAll.Revealment
open scoped Classical
set_option maxHeartbeats 1300000
local instance averagedOrderSpace (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance averagedOrderDiscrete (n : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-- Gaussian cut probabilities after averaging over precisely the independent
permutation used for the environment-dependent integer budget. The limit is
in probability on the original graph and labels at each fixed real cut.
The paper's actual good-event indicator sends the reference to zero off the event. -/
theorem original_environment_product_tail {d : ℕ → ℝ} {c qmin B : ℝ} (cp : 0<c) (qp : 0<qmin)
    (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2})
    (budget : ∀ n,∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (valid : ∀ n r G,budget n r G≤n) :
    let P := referenceEnvironmentLaw ν μ
    let l := environmentFilter P
    let N (i : EnvironmentPoint) := (i.1:ℝ)
    let D (i : EnvironmentPoint) := d i.1
    let q (i : EnvironmentPoint) := (ν i.1).real {2}
    let v (i : EnvironmentPoint) := projectedCoefficients c (D i) (q i) i
    let k (i : EnvironmentPoint) := (selectedCenter (v i) (N i) (D i) B).1
    let F (i : EnvironmentPoint) := (selectedCenter (v i) (N i) (D i) B).2
    let M i := (v i).secondCount*(D i/N i)^2
    let mass i a := retainedMass (1+D i/N i*(v i).susceptibility)
      ((v i).susceptibility/N i*a) ((D i/N i)^2*(v i).third) (F i)
    let w i := sqrt (N i/(q i*(D i)^3))
    let G (i : EnvironmentPoint) := (graph i.2.2).induce {j | i.2.1 j=1}
    let b (i : EnvironmentPoint) := budget i.1 i.2.1 (G i)
    let θ (i : ReferenceOrderPoint) := imageSet (prefixTemplate (⟨b (underlying i),Nat.lt_succ_of_le (valid _ _ _)⟩ : Fin (i.1+1))) i.2.2
    let Z (i : EnvironmentPoint) (u : (G i).ConnectedComponent) := (ordinaryBlock i.2.1 (G i) u).card
    let hit (i : ReferenceOrderPoint) := univ.filter fun v : (G (underlying i)).ConnectedComponent => θ i∈seedHit (ordinaryBlock i.2.1.1 (G (underlying i)) v)
    let a i := M i*mass i (b i)/w i
    let rate (e : EnvironmentPoint) := (μ e.1).real {true}
    let miss (e : EnvironmentPoint) (u : (G e).ConnectedComponent) := (1-rate e)^(⌊F e⌋₊*Z e u)
    let bitLaw (e : EnvironmentPoint) (u : (G e).ConnectedComponent) := coin (1-miss e u)
      (sub_le_self _ (pow_nonneg (sub_nonneg.mpr measureReal_le_one) _))
    let weight (i : ReferenceOrderPoint) (u : (G (underlying i)).ConnectedComponent) :=
      if u∈hit i then 0 else a (underlying i)*Z (underlying i) u
    let product (i : ReferenceOrderPoint) := (Measure.pi (bitLaw (underlying i))).map
      (weightedBernoulli (bitLaw (underlying i)) (weight i))
    let U (n : ℕ) := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
    ∀ X : ℝ,(∀ᶠ i in l,|((b i:ℝ)-k i)/w i|≤X) → ∀ x : ℝ,
    ∀ A₀ : ℝ,20<A₀ → Tendsto (fun e : EnvironmentPoint =>
      if referenceGoodEvent c A₀ (d e.1) ((ν e.1).real {2}) e then
        ∫ perm,(product ⟨e.1,e.2,perm⟩).real (Ici (-x)) ∂U e.1 else if -x≤0 then 1 else 0)
      l (𝓝 (standardCDF (x/sqrt c))) := by
  intro P l N D q v k F M mass w G b θ Z hit a rate miss bitLaw weight product U X coord x A₀ large
  let y := standardCDF (x/sqrt c)
  let f (n : ℕ) (z : ReferenceInput n × Equiv.Perm (Fin n)) := (product ⟨n,z⟩).real (Ici (-x))
  haveI (e : EnvironmentPoint) (u : (G e).ConnectedComponent) : IsProbabilityMeasure (bitLaw e u) := by
    dsimp only [bitLaw]; infer_instance
  haveI (i : ReferenceOrderPoint) : IsProbabilityMeasure (product i) := by dsimp only [product]; apply isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  letI (n : ℕ) : IsProbabilityMeasure (U n) := by dsimp only [U]; infer_instance
  have cap (n : ℕ) (z : ReferenceInput n × Equiv.Perm (Fin n)) : |f n z-y|≤1+|y| := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (show 0≤f n z from measureReal_nonneg)]
    exact add_le_add_right (show f n z≤1 from measureReal_le_one) _
  have conditional := (original_reference_product_limits cp qp Bp largeB pos lower upper ν μ
    label edge two budget valid X coord).2.1 x
  have avg := conditional_average_limit P U f y (1+|y|) cap conditional
  apply avg.congr'
  filter_upwards [original_reference_good_event cp qp (lt_trans (by norm_num : (0:ℝ)<20) large) pos lower upper ν μ label edge two] with e good
  rw [if_pos good]

end GTAll.Quenched
