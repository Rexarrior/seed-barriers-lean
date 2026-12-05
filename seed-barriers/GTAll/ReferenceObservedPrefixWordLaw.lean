import GTAll.ReferenceOriginalWordWeak
import GTAll.ReferenceObservedPrefixCoordinates
import GTAll.QuenchedPrefixObservation
namespace GTAll.Quenched
open MeasureTheory Filter Finset Set Topology Real GTAll.Marks GTAll.SeedCoupling GTAll.ERCenter GTAll.Service GTAll.GaussianLimit
open GTAll.Revealment
open scoped Classical
set_option maxHeartbeats 1200000
attribute [local irreducible] wordReferenceLaw weightedBernoulli coin ordinaryBlock selectedCenter retainedMass projectedCoefficients imageSet prefixTemplate seedHit
local instance observedWordOrderSpace (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance observedWordOrderDiscrete (n : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-- Original graph-word reference CLT at the actual environmental cut used
in conditional prefix matching. No localization or rank-room assumption
is imposed on this observation-dependent test budget. -/
theorem reference_law_at_observed_prefix_cut {d : ℕ → ℝ} {c qmin B : ℝ} (y A : ℝ) (largeA : 20<A) (cp : 0<c) (qp : 0<qmin)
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
    Tendsto (fun e : EnvironmentPoint => if referenceGoodEvent c A (D e) (q e) e then
      orderMixture (PMF.uniformOfFintype (Equiv.Perm (Fin e.1))).toMeasure (law e)
      else (⟨Measure.dirac 0,inferInstance⟩ : ProbabilityMeasure ℝ))
      l (𝓝 (⟨ProbabilityTheory.gaussianReal 0 ⟨c,cp.le⟩,inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  intro P l N D q v k F G w b a seed law
  let budget (n : ℕ) (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r)) :=
    min ⌊prefixObservedCenter c (d n) ((ν n).real {2}) B ⟨r,H⟩+y*sqrt (n/((ν n).real {2}*(d n)^3))⌋₊ n
  have coords := (observed_shifted_prefix_coordinates y cp qp Bp largeB pos lower upper ν μ label edge two).2
  have bound : ∀ᶠ i in l,|((b i:ℝ)-k i)/w i|≤|y|+1 := by
    filter_upwards [Metric.tendsto_nhds.mp coords 1 zero_lt_one] with i good
    change dist (((b i:ℝ)-k i)/w i) y<1 at good
    rw [Real.dist_eq] at good
    let t := ((b i:ℝ)-k i)/w i
    have tri : |t|≤|t-y|+|y| := by simpa only [sub_add_cancel] using abs_add_le (t-y) y
    linarith only [tri,good]
  have be (i : EnvironmentPoint) : budget i.1 i.2.1 (G i)=b i := by
    change min ⌊prefixObservedCenter c (D i) (q i) B (prefixObservation i.2)+y*w i⌋₊ i.1=b i
    rw [prefix_observed_center_exact]
  have loc : ∀ᶠ i in l,|((budget i.1 i.2.1 (G i):ℝ)-k i)/w i|≤|y|+1 := by
    simpa only [be] using bound
  have raw := original_word_conditional_weak cp qp Bp largeB pos lower upper ν μ label edge two budget
    (fun n _ _ => min_le_right _ n) ord scan walk delay (|y|+1) loc A largeA
    (fun i => ⌊F i⌋₊) (.of_forall fun _ => le_rfl)
  dsimp only at raw
  dsimp only [G] at be
  have finEq (i : EnvironmentPoint) :
      (⟨budget i.1 i.2.1 ((graph i.2.2).induce {j | i.2.1 j=1}),Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (i.1+1))=
      ⟨b i,Nat.lt_succ_of_le (min_le_right _ _)⟩ := Fin.ext (be i)
  simpa only [finEq,be,law,seed,a,F,G,w,k,v,D,N,q,l,P] using raw
end GTAll.Quenched
