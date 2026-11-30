import GTAll.ReferenceWordProbability
import GTAll.ReferenceOrderWeakLaw
import GTAll.ReferencePhysicalProductCLT
import GTAll.ReferencePhysicalGoodEvent
import GTAll.DeadlineUniformGrowth

namespace GTAll.Quenched
open MeasureTheory Filter Finset Set Topology Real GTAll.Marks GTAll.SeedCoupling GTAll.ERCenter GTAll.Service GTAll.GaussianLimit
open GTAll.Revealment
open scoped Classical
set_option maxHeartbeats 1200000
attribute [local irreducible] wordReferenceLaw weightedBernoulli coin ordinaryBlock selectedCenter retainedMass projectedCoefficients imageSet prefixTemplate seedHit
local instance weakWordOrderSpace (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance weakWordOrderDiscrete (n : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

private theorem recounted_product {I : Type*} (f g : Fintype I) (b b' : I → Measure Bool)
    (w w' : I → ℝ) (laws : b=b') (weights : w=w') :
    (letI := f; (Measure.pi b).map (weightedBernoulli b w))=
      (letI := g; (Measure.pi b').map (weightedBernoulli b' w')) := by
  cases Subsingleton.elim f g
  subst b' w'
  rfl

/-- Conditional weak convergence in (qc-reference) on the original
edges with private completion cells, averaged over the independent exact
seed permutation. The environment determines the integer budget. The
delay vector and order rules are arbitrary frozen choices, and every
prefix length reaching the empirical rank has the same limit. -/
theorem original_word_conditional_weak {d : ℕ → ℝ} {c qmin B : ℝ} (cp : 0<c) (qp : 0<qmin)
    (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2})
    (budget : ∀ n,∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (valid : ∀ n r G,budget n r G≤n)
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
    let b (i : EnvironmentPoint) := budget i.1 i.2.1 (G i)
    let w i := sqrt (N i/(q i*(D i)^3))
    let a i := (v i).secondCount*(D i/N i)^2*retainedMass (1+D i/N i*(v i).susceptibility)
      ((v i).susceptibility/N i*(b i)) ((D i/N i)^2*(v i).third) (F i)/w i
    let seed (e : EnvironmentPoint) (perm : Equiv.Perm (Fin e.1)) := imageSet
      (prefixTemplate (⟨b e,Nat.lt_succ_of_le (valid _ _ _)⟩ : Fin (e.1+1))) perm
    ∀ X : ℝ,(∀ᶠ i in l,|((b i:ℝ)-k i)/w i|≤X) → ∀ A : ℝ,20<A →
    ∀ f : EnvironmentPoint → ℕ,(∀ᶠ e in l,⌊F e⌋₊≤f e) →
    let law (e : EnvironmentPoint) (perm : Equiv.Perm (Fin e.1)) := wordReferenceLaw e.2.1 (G e) (seed e perm)
      (delay e.1 e.2.1 (G e) (seed e perm)) (ord e.1) (scan e.1) (walk e.1 e.2.1 (G e))
      (f e) ⌊F e⌋₊ ((μ e.1).real {true}) measureReal_le_one (a e)
    Tendsto (fun e : EnvironmentPoint => if referenceGoodEvent c A (D e) (q e) e then
      orderMixture (PMF.uniformOfFintype (Equiv.Perm (Fin e.1))).toMeasure (law e)
      else (⟨Measure.dirac 0,inferInstance⟩ : ProbabilityMeasure ℝ))
      l (𝓝 (⟨ProbabilityTheory.gaussianReal 0 ⟨c,cp.le⟩,inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  intro P l N D q v k F G b w a seed X coord A large f room law
  let U (n : ℕ) := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
  letI (n : ℕ) : IsProbabilityMeasure (U n) := by dsimp only [U]; infer_instance
  let L := environmentFilter (environmentWithOrder ν μ)
  have lift : Tendsto underlying L l := environment_order_projection ν μ
  have validEdge : ∀ᶠ e : EnvironmentPoint in l,0<(μ e.1).real {true} ∧ (μ e.1).real {true}<1 := by
    have cut : ∀ᶠ n : ℕ in atTop,0<(μ n).real {true} ∧ (μ n).real {true}<1 := by
      filter_upwards [edge,pos,eventually_gt_atTop (0:ℕ),deadline_uniform_growth 1 zero_lt_one pos lower upper] with n rate dp np growth
      rw [rate]; exact ⟨div_pos dp (by exact_mod_cast np),growth.2.2.2.2.1⟩
    exact (environment_index_tendsto P).eventually cut
  let z (e : EnvironmentPoint) (u : (G e).ConnectedComponent) := (ordinaryBlock e.2.1 (G e) u).card
  let hits (i : ReferenceOrderPoint) := univ.filter fun u : (G (underlying i)).ConnectedComponent =>
    seed (underlying i) i.2.2∈seedHit (ordinaryBlock i.2.1.1 (G (underlying i)) u)
  let bL (e : EnvironmentPoint) (u : (G e).ConnectedComponent) := coin (1-(1-(μ e.1).real {true})^(⌊F e⌋₊*z e u))
    (sub_le_self _ (pow_nonneg (sub_nonneg.mpr measureReal_le_one) _))
  let weights (i : ReferenceOrderPoint) (u : (G (underlying i)).ConnectedComponent) :=
    if u∈hits i then 0 else a (underlying i)*z (underlying i) u
  let prodLaw (i : ReferenceOrderPoint) := (Measure.pi (bL (underlying i))).map
    (weightedBernoulli (bL (underlying i)) (weights i))
  let normal : ProbabilityMeasure ℝ := ⟨ProbabilityTheory.gaussianReal 0 ⟨c,cp.le⟩,inferInstance⟩
  have joint : Tendsto (fun i : ReferenceOrderPoint => law (underlying i) i.2.2) L (𝓝 normal) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro test
    have t : Tendsto (fun i => ∫ z,test z ∂prodLaw i) L (𝓝 (∫ z,test z ∂(normal : Measure ℝ))) :=
      (original_reference_product_limits cp qp Bp largeB pos lower upper ν μ label edge two
      budget valid X coord).2.2 test
    apply t.congr'
    filter_upwards [lift.eventually room,lift.eventually validEdge] with i hF rates
    let e := underlying i
    have id := word_reference_canonical e.2.1 (G e) (seed e i.2.2) (delay e.1 e.2.1 (G e) (seed e i.2.2))
      (ord e.1) (scan e.1) (walk e.1 e.2.1 (G e)) (f e) ⌊F e⌋₊ hF rates.1 rates.2 (a e)
    apply congrArg (fun m : Measure ℝ => ∫ z,test z ∂m)
    change prodLaw i=(law e i.2.2 : Measure ℝ)
    dsimp only [law]
    refine Eq.trans ?_ id.symm
    dsimp only [prodLaw,bL,weights,z,hits,e]
    refine recounted_product (I:=(G e).ConnectedComponent) _ _ _ _ _ _ ?_ ?_
    · rfl
    · funext u
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have avg := order_mixture_weak_limit P U (fun n e perm => law ⟨n,e⟩ perm) normal joint
  apply avg.congr'
  filter_upwards [original_reference_good_event cp qp (lt_trans (by norm_num : (0:ℝ)<20) large)
    pos lower upper ν μ label edge two] with e good
  rw [if_pos good]

end GTAll.Quenched
