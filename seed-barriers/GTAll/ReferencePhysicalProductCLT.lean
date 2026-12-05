import GTAll.ReferencePhysicalConditionalVariance
import GTAll.ReferenceFilteredWeakLimit
import GTAll.CubeProbability

namespace GTAll.Quenched
open MeasureTheory Filter Finset Set Topology Real GTAll.Marks GTAll.SeedCoupling GTAll.ERCenter GTAll.GaussianLimit
open GTAll.Revealment
open scoped Classical
open scoped BoundedContinuousFunction
set_option maxHeartbeats 1300000
local instance charOrderSpace (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance charOrderDiscrete (n : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-- The exact centered Bernoulli hit product at the empirical rank of the
physical reference converges to the Gaussian characteristic function on the
graph/labels/order filter. The unconditioned graph is used to choose the
environment and budget. This is the product law before averaging over seeds. -/
theorem original_reference_product_limits {d : ℕ → ℝ} {c qmin B : ℝ} (cp : 0<c) (qp : 0<qmin)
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
    let L := environmentFilter (environmentWithOrder ν μ)
    ∀ X : ℝ,(∀ᶠ i in l,|((b i:ℝ)-k i)/w i|≤X) →
    (∀ t : ℝ,Tendsto (fun i => charFun (product i) t) L (𝓝 (Complex.exp (-((c*t^2:ℝ):ℂ)/2)))) ∧
    (∀ x : ℝ,Tendsto (fun i => (product i).real (Ici (-x))) L (𝓝 (standardCDF (x/sqrt c)))) ∧
    ∀ f : ℝ →ᵇ ℝ,Tendsto (fun i => ∫ z,f z ∂product i) L (𝓝 (∫ z,f z ∂ProbabilityTheory.gaussianReal 0 ⟨c,cp.le⟩)) := by
  intro P l N D q v k F M mass w G b θ Z hit a rate miss bitLaw weight product L X coord
  have lift : Tendsto underlying L l := environment_order_projection ν μ
  have idx := environment_index_tendsto P
  have coeff := (original_reference_gaussian_mass cp qp Bp largeB pos lower upper ν μ label edge two
    (fun e => (b e:ℝ)) X coord).1
  have largest := original_reference_max_weight cp qp pos lower upper ν μ label edge two
    (fun e => M e*mass e (b e)) coeff
  have variance := original_conditional_variance_limit cp qp Bp largeB pos lower upper ν μ label edge two budget valid X coord
  have param (e : EnvironmentPoint) (u : (G e).ConnectedComponent) : (bitLaw e u).real {true}=1-miss e u := by
    have low : 0≤1-miss e u := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr measureReal_le_one) (sub_le_self _ measureReal_nonneg))
    exact coin_atom _ low _ true
  haveI (e : EnvironmentPoint) (u : (G e).ConnectedComponent) : IsProbabilityMeasure (bitLaw e u) := by dsimp only [bitLaw]; infer_instance
  letI (i : ReferenceOrderPoint) (u : (G (underlying i)).ConnectedComponent) : IsProbabilityMeasure (bitLaw (underlying i) u) := by
    dsimp only [bitLaw]; infer_instance
  apply filtered_bernoulli_reference_limits L _ (fun i => bitLaw (underlying i)) weight cp
  · intro δ dp
    filter_upwards [lift.eventually (largest δ dp)] with i all
    intro u
    dsimp only [weight]
    split_ifs
    · simpa only [abs_zero] using dp.le
    · change |M (underlying i)*mass (underlying i) (b (underlying i))/w (underlying i)*(Z (underlying i) u:ℝ)|≤δ
      simpa only [div_mul_eq_mul_div] using (all u).le
  · apply variance.congr'
    filter_upwards [lift.eventually (idx.eventually edge)] with i same
    let e := underlying i
    have re : D e/N e=rate e := same.symm
    simp_rw [param,sub_sub_cancel]
    change (a e)^2*∑ u∈univ \ hit i,(Z e u:ℝ)^2*(1-D e/N e)^(⌊F e⌋₊*Z e u)*(1-(1-D e/N e)^(⌊F e⌋₊*Z e u))=
      ∑ u,(1-miss e u)*miss e u*(weight i u)^2
    rw [re,mul_sum,show Finset.univ \ hit i=Finset.univ.filter (fun x => x∉hit i) by ext u; simp,sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases mem : u∈hit i
    · simp [weight,mem]
    · simp only [weight,mem,ite_false,not_false_eq_true,ite_true,miss]; ring

end GTAll.Quenched
