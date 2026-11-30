import GTAll.CubeProbability

namespace GTAll.Revealment

open MeasureTheory Finset
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def others (i : ι) (b : Bits ι) : {j : ι // j≠i} → Bool := fun j => b j

def insertBit (i : ι) (b : {j : ι // j≠i} → Bool) (v : Bool) : Bits ι :=
  fun j => if h : j=i then v else b ⟨j,h⟩

/-- E_{-i} expressed using the actual marginal law of the unqueried coordinates. -/
theorem marginal_energy (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) (z : Bits ι → ℂ) :
    dirichlet p z=∑ i,p i*(1-p i)*
      ∫ x,‖z (insertBit i x true)-z (insertBit i x false)‖^2 ∂(cube p hp).map (others i) := by
  apply sum_congr rfl; intro i _
  have eq (b : Bits ι) (v : Bool) : insertBit i (others i b) v=Function.update b i v := by
    funext j; by_cases h : j=i
    · subst j; simp [insertBit]
    · simp [insertBit,others,h,Function.update_of_ne h]
  rw [integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  simp only [eq,cube_integral]

/-- Full statement with global square-integrability on the independent product space.
    Both sides of the energy term, including the (m+1) denominator, are in physical bit units. -/
theorem revealment_after_private_averaging (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1)
    (T : Ω → Tree ι ℂ) (jm : ∀ b A, MeasurableSet {v | ((T v).run b).1=A})
    (om : ∀ b,AEStronglyMeasurable (fun v => ((T v).run b).2) μ)
    (bound : ∀ b,∀ᵐ v ∂μ,‖((T v).run b).2‖≤1) :
    let ψ := fun b v => ((T v).run b).2
    let y := fun b => ∫ v,ψ b v ∂μ
    let D := revealment p μ T
    (∀ j : ℕ,0<j →
      (∫ b,‖projection p j y b‖^2 ∂cube p hp)≤j*D*joint p μ (fun b v => ‖ψ b v-meanC p y‖^2) ∧
      j*D*joint p μ (fun b v => ‖ψ b v-meanC p y‖^2)≤j*D) ∧
    ∀ φ : Bits ι × Ω → ℂ,MemLp φ 2 ((cube p hp).prod μ) → ∀ m : ℕ,0<m →
      let z := fun b => ∫ v,φ (b,v) ∂μ
      (∫ b,‖z b-meanC p z‖^2 ∂cube p hp)≤m*(m+1:ℝ)*D+
        2*joint p μ (fun b v => ‖φ (b,v)-ψ b v‖^2)+
        (∑ i,p i*(1-p i)*(∫ x,‖z (insertBit i x true)-z (insertBit i x false)‖^2
          ∂(cube p hp).map (others i)))/(m+1) := by
  obtain ⟨layer,energy⟩ := private_revealment p hp T jm om bound
  constructor
  · intro j hj; rw [cube_integral]; exact layer j hj
  · intro φ hφ m hm
    have e := energy (Function.curry φ) (square_sections p hp hφ) m hm
    dsimp only
    rw [cube_integral,←marginal_energy p hp (fun b => ∫ v,φ (b,v) ∂μ)]; exact e

end GTAll.Revealment
