import GTAll.ReferenceObservedPrefixWordLaw
import GTAll.ReferenceMovingSignProbability
import GTAll.ReferenceObservedPrefixCoordinates
import GTAll.QuenchedPrefixObservation
namespace GTAll.Quenched
open MeasureTheory Filter Finset Set Topology Real GTAll.Marks GTAll.SeedCoupling GTAll.ERCenter GTAll.Service GTAll.GaussianLimit
open GTAll.Revealment
open scoped Classical
set_option maxHeartbeats 1200000
attribute [local irreducible] wordReferenceLaw weightedBernoulli coin ordinaryBlock selectedCenter retainedMass projectedCoefficients imageSet prefixTemplate seedHit
local instance testedWordOrderSpace (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance testedWordOrderDiscrete (n : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-- The strict sign and closed small-ball probabilities at the actually rounded
physical budget and empirical minimizing rank on the original graph law. -/
theorem moving_sign_on_original_observed_prefix {d : ℕ → ℝ} {c qmin B : ℝ} (y A : ℝ) (largeA : 20<A) (cp : 0<c) (qp : 0<qmin)
    (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2})
    (ord scan : ∀ n,Equiv.Perm (Fin n))
    (walk : ∀ n,∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (delay : ∀ n,∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → Finset (Fin n) → Fin n → ℝ) :
    let P := referenceEnvironmentLaw ν μ
    let l := environmentFilter P
    let N (i : EnvironmentPoint) := (i.1:ℝ)
    let D (i : EnvironmentPoint) := d i.1
    let q (i : EnvironmentPoint) := (ν i.1).real {2}
    let v (i : EnvironmentPoint) := projectedCoefficients c (D i) (q i) i
    let k (i : EnvironmentPoint) := (selectedCenter (v i) (N i) (D i) B).1
    let F (i : EnvironmentPoint) := (selectedCenter (v i) (N i) (D i) B).2
    let G (i : EnvironmentPoint) := (graph i.2.2).induce {j | i.2.1 j=1}
    let w i := sqrt (N i/(q i*(D i)^3))
    let b (i : EnvironmentPoint) := min ⌊k i+y*w i⌋₊ i.1
    let a i := (v i).secondCount*(D i/N i)^2*retainedMass (1+D i/N i*(v i).susceptibility)
      ((v i).susceptibility/N i*(b i)) ((D i/N i)^2*(v i).third) (F i)/w i
    let seed (e : EnvironmentPoint) (perm : Equiv.Perm (Fin e.1)) := imageSet
      (prefixTemplate (⟨b e,Nat.lt_succ_of_le (min_le_right _ e.1)⟩ : Fin (e.1+1))) perm
    let law (e : EnvironmentPoint) (perm : Equiv.Perm (Fin e.1)) := wordReferenceLaw e.2.1 (G e) (seed e perm)
      (delay e.1 e.2.1 (G e) (seed e perm)) (ord e.1) (scan e.1) (walk e.1 e.2.1 (G e))
      ⌊F e⌋₊ ⌊F e⌋₊ ((μ e.1).real {true}) measureReal_le_one (a e)
    let W (e : EnvironmentPoint) := if referenceGoodEvent c A (D e) (q e) e then
      orderMixture (PMF.uniformOfFintype (Equiv.Perm (Fin e.1))).toMeasure (law e)
      else (⟨Measure.dirac 0,inferInstance⟩ : ProbabilityMeasure ℝ)
    let z e := ((b e:ℝ)-k e)/w e
    Tendsto (fun e => (W e : Measure ℝ).real (Ioi (-z e))) l (𝓝 (standardCDF (y/sqrt c))) ∧
    ∀ err : EnvironmentPoint → ℝ,Tendsto err l (𝓝 0) → (∀ᶠ e in l,0≤err e) →
      Tendsto (fun e => (W e : Measure ℝ).real {t | |z e+t|≤err e}) l (𝓝 0) := by
  intro P l N D q v k F G w b a seed law W z
  have weak := reference_law_at_observed_prefix_cut y A largeA cp qp Bp largeB pos lower upper ν μ label edge two ord scan walk delay
  have coord := (observed_shifted_prefix_coordinates y cp qp Bp largeB pos lower upper ν μ label edge two).2
  exact ⟨(moving_reference_half_lines l W cp weak z coord).1,fun err small nonnegative =>
    moving_reference_small_ball l W cp weak z err coord small nonnegative⟩
end GTAll.Quenched
