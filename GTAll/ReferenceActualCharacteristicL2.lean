import GTAll.ReferenceCharacteristicMeanSquare

namespace GTAll.Quenched
open MeasureTheory Filter Finset Set Topology Real GTAll.Marks GTAll.SeedCoupling GTAll.ERCenter GTAll.Service GTAll.GaussianLimit
open scoped Classical
local instance meanSquareOrderSpace (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance meanSquareOrderDiscrete (n : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩
attribute [local irreducible] wordReferenceLaw orderMixture referenceGoodEvent projectedCoefficients

/-- The graph-observed characteristic function of the normalized
reference variable converges in mean square. The actual masked phase
and its Dirichlet and approximation errors are separate quantities. -/
theorem actual_reference_characteristic_mean_square {d : ℕ → ℝ} {c qmin B : ℝ} (cp : 0<c) (qp : 0<qmin)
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
    let randomLaw (e : EnvironmentPoint) := if referenceGoodEvent c A (D e) (q e) e then
      orderMixture (PMF.uniformOfFintype (Equiv.Perm (Fin e.1))).toMeasure (law e)
      else (⟨Measure.dirac 0,inferInstance⟩ : ProbabilityMeasure ℝ)
    ∀ t : ℝ,Tendsto (fun n => ∫ e,‖charFun (randomLaw ⟨n,e⟩ : Measure ℝ) t-
      Complex.exp (-((c*t^2:ℝ):ℂ)/2)‖^2 ∂P n) atTop (𝓝 0) := by
  intro P l N D q v k F G b w a seed X coord A large f room law randomLaw t
  let normal : ProbabilityMeasure ℝ := ⟨ProbabilityTheory.gaussianReal 0 ⟨c,cp.le⟩,inferInstance⟩
  have weak : Tendsto randomLaw l (𝓝 normal) := original_word_conditional_weak cp qp Bp largeB pos lower upper
    ν μ label edge two budget valid ord scan walk delay X coord A large f room
  letI (n : ℕ) : IsProbabilityMeasure (P n) := by dsimp only [P]; infer_instance
  have result := conditional_reference_characteristic_l2 P randomLaw normal weak t
  have val : charFun (normal : Measure ℝ) t=Complex.exp (-((c*t^2:ℝ):ℂ)/2) := by
    change charFun (ProbabilityTheory.gaussianReal 0 ⟨c,cp.le⟩) t=_
    rw [ProbabilityTheory.charFun_gaussianReal]
    congr 1; push_cast; ring
  simpa only [val] using result
end GTAll.Quenched
