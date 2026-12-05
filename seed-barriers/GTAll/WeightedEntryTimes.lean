import GTAll.PathProbability

namespace GTAll.Quenched
open MeasureTheory ProbabilityTheory Finset GTAll.Path
open Classical
variable {C Ω : Type*} [Fintype C] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Expected squared maximum for independently distributed first-entry
    ranks of nonnegative component masses, on any integer rank interval. -/
theorem entry_modulus (T : C → Ω → ℕ) (tm : ∀ c,Measurable (T c)) (ind : iIndepFun T μ)
    (z : C → ℝ) (mass : ∀ c,0≤z c) (u v : ℕ) :
    let G (h : ℕ) (ω : Ω) := ∑ c,if u<T c ω ∧ T c ω≤u+h then z c else 0
    (∫ ω,(running (fun h => G h ω-∫ y,G h y ∂μ) v)^2 ∂μ) ≤
      16*∑ c,(z c)^2*μ.real {ω | u<T c ω ∧ T c ω≤u+v} := by
  let event (c : C) (h : ℕ) := {ω | u<T c ω ∧ T c ω≤u+h}
  let lift (c : C) (i h : ℕ) := if u < i ∧ i ≤ u+h then z c else 0
  let X (c : C) (ω : Ω) (h : ℕ) := lift c (T c ω) h
  have hmE (c h) : MeasurableSet (event c h) :=
    (measurableSet_lt measurable_const (tm c)).inter (measurableSet_le (tm c) measurable_const)
  have hmX c : Measurable (X c) := (measurable_of_countable (lift c)).comp (tm c)
  have hiX : iIndepFun X μ := ind.comp (fun c => lift c) (fun c => measurable_of_countable _)
  have hl c h : MemLp (fun ω => X c ω h) 2 μ := by
    have eq : (fun ω => X c ω h)=(event c h).indicator (fun _ => z c) := by
      funext ω; simp [X,lift,event,Set.indicator_apply]
    rw [eq]
    exact (memLp_const (z c)).indicator (hmE c h)
  have zero c ω : X c ω 0=0 := by simp [X,lift]
  have mono c ω k (_ : k<v) : X c ω k≤X c ω (k+1) := by
    unfold X lift; split_ifs with a b b
    · rfl
    · omega
    · exact mass c
    · rfl
  have changeG (h : ℕ) (ω : Ω) :
      (∑ c,X c ω h)-(∫ y,∑ c,X c y h ∂μ)=∑ c,(X c ω h-∫ y,X c y h ∂μ) := by
    rw [integral_finset_sum _ (fun c _ => (hl c h).integrable one_le_two),sum_sub_distrib]
  have endpoint c : (∫ ω,(X c ω v)^2 ∂μ)=(z c)^2*μ.real (event c v) := by
    have eq : (fun ω => (X c ω v)^2)=(event c v).indicator (fun _ => (z c)^2) := by
      funext ω; by_cases h : ω∈event c v <;> simp [X,lift,Set.indicator_apply,event] at h ⊢
    rw [eq,integral_indicator (hmE c v),setIntegral_const]; simp [mul_comm]
  have bound := independent_grid X v hmX hiX hl zero mono
  simp_rw [←changeG,endpoint] at bound
  exact bound

end GTAll.Quenched
