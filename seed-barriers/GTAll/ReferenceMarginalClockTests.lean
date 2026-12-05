import GTAll.ReferenceOriginalWordWeak
import GTAll.ReferenceOriginalClockLaw

namespace GTAll.Quenched
open MeasureTheory Filter Finset Set Topology Real GTAll.Marks GTAll.SeedCoupling GTAll.ERCenter GTAll.Service GTAll.GaussianLimit GTAll.Clocks
open scoped Classical BoundedContinuousFunction
local instance referenceTestOrderSpace (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance referenceTestOrderDiscrete (n : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩
attribute [local irreducible] wordReferenceLaw selectedCenter projectedCoefficients referenceGoodEvent orderMixture
set_option maxHeartbeats 500000

/-- The conditional test integral in (qc-reference) includes both private
inputs: the actual exponential clock vector and the exact uniform seed
order. The limit holds in probability over the observed environment. -/
theorem original_clock_and_seed_reference_tests {d : ℕ → ℝ} {c qmin B : ℝ} (cp : 0<c) (qp : 0<qmin)
    (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2})
    (budget : ∀ n,∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (valid : ∀ n r G,budget n r G≤n)
    (ord scan : ∀ n,Equiv.Perm (Fin n))
    (walk : ∀ n,∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) :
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
    ∀ X : ℝ,(∀ᶠ i in l,|((b i:ℝ)-k i)/w i|≤X) → ∀ A : ℝ,0<A →
    ∀ f : EnvironmentPoint → ℕ,(∀ᶠ e in l,⌊F e⌋₊≤f e) →
    let kernel (e : EnvironmentPoint) (perm : Equiv.Perm (Fin e.1)) (E : Fin e.1 → ℝ) :=
      wordReferenceLaw e.2.1 (G e) (seed e perm) E (ord e.1) (scan e.1) (walk e.1 e.2.1 (G e))
        (f e) ⌊F e⌋₊ ((μ e.1).real {true}) measureReal_le_one (a e)
    ∀ test : ℝ →ᵇ ℝ,Tendsto (fun e : EnvironmentPoint =>
      if referenceGoodEvent c A (D e) (q e) e then
        ∫ perm, (∫ z,test z ∂((clockProduct e.1).bind (fun E => (kernel e perm E : Measure ℝ))))
          ∂(PMF.uniformOfFintype (Equiv.Perm (Fin e.1))).toMeasure
      else test 0) l (𝓝 (∫ z,test z ∂ProbabilityTheory.gaussianReal 0 ⟨c,cp.le⟩)) := by
  intro P l N D q v k F G b w a seed X coord A large f room kernel test
  have weak := original_word_conditional_weak cp qp Bp largeB pos lower upper ν μ label edge two
    budget valid ord scan walk (fun _ _ _ _ _ => 0) X coord 21 (by norm_num) f room
  have lim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak test
  have cut : ∀ᶠ n : ℕ in atTop,0<(μ n).real {true} ∧ (μ n).real {true}<1 := by
    filter_upwards [edge,pos,eventually_gt_atTop (0:ℕ),deadline_uniform_growth 1 zero_lt_one pos lower upper] with n rate dp np growth
    rw [rate]; exact ⟨div_pos dp (by exact_mod_cast np),growth.2.2.2.2.1⟩
  apply lim.congr'
  filter_upwards [room,(environment_index_tendsto P).eventually cut,
    original_reference_good_event cp qp (by norm_num : (0:ℝ)<21) pos lower upper ν μ label edge two,
    original_reference_good_event cp qp large pos lower upper ν μ label edge two]
    with e fits rates good21 good
  rw [if_pos good21,if_pos good]
  rw [order_mixture_test]
  apply integral_congr_ae
  filter_upwards with perm
  have eq := physical_reference_integrate_clocks e.2.1 (G e) (seed e perm) (ord e.1) (scan e.1)
    (walk e.1 e.2.1 (G e)) (f e) ⌊F e⌋₊ fits rates.1 rates.2 (a e) (clockProduct e.1)
  exact congrArg (fun m : Measure ℝ => ∫ z,test z ∂m) eq.symm

end GTAll.Quenched
