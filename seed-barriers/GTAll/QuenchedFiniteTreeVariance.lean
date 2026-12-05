import GTAll.QuenchedExactPrivateSeeds
namespace GTAll.Revealment
open Set MeasureTheory Finset
variable {I Ω : Type*} [Fintype I] [DecidableEq I]
    [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

/-- The finite-cube revealment inequality with the error charged to
one exceptional event in the actual seed-by-edge product space. Each
fixed choice of the service durations can use its own tree and event. -/
theorem finite_seed_tree_variance (p : I → ℝ) (hp : ∀ i,0<p i ∧ p i<1)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Tree I ℂ) (φ : Bits I → Ω → ℂ)
    (unit : ∀ s b,‖((T s).run b).2‖≤1) (E : Set (Ω×Bits I))
    (err : ∀ s b,‖φ b s-((T s).run b).2‖^2≤E.indicator (fun _ => (4:ℝ)) (s,b))
    {δ : ℝ} (dn : 0≤δ) (read : ∀ i : I,(μ.prod (cube p hp)).real {z : Ω×Bits I | i∈((T z.1).run z.2).1}≤δ)
    (m : ℕ) (mp : 0<m) :
    let y b := ∫ s,φ b s ∂μ
    varianceC p y≤m*(m+1:ℝ)*δ+8*(μ.prod (cube p hp)).real E+dirichlet p y/(m+1) := by
  classical
  intro y
  have variance := (private_revealment (μ:=μ) p hp T (fun _ _ => MeasurableSet.of_discrete)
    (fun b => (measurable_of_countable _).aestronglyMeasurable) (fun b => .of_forall (fun s => unit s b))).2
    φ (fun b => (memLp_two_iff_integrable_sq_norm (measurable_of_countable (φ b)).aestronglyMeasurable).mpr Integrable.of_finite) m mp
  have maxRead : revealment p μ T≤δ := by
    apply max'_le
    intro z hz
    rcases mem_insert.mp hz with rfl|v
    · exact dn
    obtain ⟨i,_,rfl⟩ := mem_image.mp v
    rw [GTAll.Service.original_address_probability p hp μ T i]
    exact read i
  let F (z : Ω×Bits I) := ‖φ z.2 z.1-((T z.1).run z.2).2‖^2
  have jointLaw : joint p μ (fun b s => F (s,b))=∫ z,F z ∂μ.prod (cube p hp) := by
    rw [joint_integral p _ (fun _ => Integrable.of_finite),integral_prod F Integrable.of_finite]
    simp only [cube_integral]
  have cost : joint p μ (fun b s => F (s,b))≤4*(μ.prod (cube p hp)).real E := by
    rw [jointLaw]
    have price := integral_mono (μ:=μ.prod (cube p hp)) (f:=F)
      (g:=E.indicator (fun _ => (4:ℝ))) Integrable.of_finite Integrable.of_finite (fun z => err z.1 z.2)
    apply price.trans_eq
    rw [integral_indicator MeasurableSet.of_discrete,setIntegral_const,smul_eq_mul,mul_comm]
  change varianceC p y≤m*(m+1:ℝ)*revealment p μ T+2*joint p μ (fun b s => F (s,b))+dirichlet p y/(m+1) at variance
  linarith only [variance,mul_le_mul_of_nonneg_left maxRead (by positivity : 0≤(m:ℝ)*(m+1)),cost]
end GTAll.Revealment
