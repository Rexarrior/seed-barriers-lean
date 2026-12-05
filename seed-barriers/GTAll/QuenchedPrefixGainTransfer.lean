import GTAll.QuenchedRunningSecondMoment
namespace GTAll.Path
open MeasureTheory Finset Set

/-- Signed tests of a finite observed prefix may be moved across a
conditional-mean identity, without assigning conditional laws to
zero-probability prefixes. -/
theorem finite_prefix_test_transfer {Ω K : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (tag : Ω → K) (F G : Ω → ℝ)
    (same : ∀ k,(∫ x in {y | tag y=k},F x ∂P)=∫ x in {y | tag y=k},G x ∂P)
    (w : K → ℝ) : (∫ x,w (tag x)*F x ∂P)=∫ x,w (tag x)*G x ∂P := by
  classical
  let E (k : K) := {x | tag x=k}
  let keys := Finset.univ.image tag
  have cover : (⋃ k∈keys,E k)=Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨tag x,Set.mem_iUnion.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x),rfl⟩⟩
  have dj : (keys : Set K).PairwiseDisjoint E := by
    intro i _ j _ ne
    exact Set.disjoint_left.mpr (fun _ hi hj => ne (hi.symm.trans hj))
  have price (Y : Ω → ℝ) : (∫ x,w (tag x)*Y x ∂P)=∑ k∈keys,w k*∫ x in E k,Y x ∂P := by
    have part := integral_finset_biUnion (μ:=P) (f:=fun x => w (tag x)*Y x) keys
      (fun _ _ => MeasurableSet.of_discrete) dj (fun _ _ => Integrable.of_finite)
    rw [cover,setIntegral_univ] at part
    rw [part]
    apply sum_congr rfl
    intro k _
    rw [←integral_const_mul]
    apply setIntegral_congr_fun MeasurableSet.of_discrete
    intro x hx
    exact congrArg (fun j => w j*Y x) (show tag x=k from hx)
  rw [price,price]
  exact sum_congr rfl (fun k _ => congrArg (fun t => w k*t) (same k))

/-- Comparison of absolute deviations with an arbitrary nonnegative
adapted gain, including the gains of the running maximum. -/
theorem finite_prefix_gain_transfer {Ω K : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (tag : Ω → K) (x : K → ℝ) (y : Ω → ℝ)
    (same : ∀ k,(∫ ω in {z | tag z=k},x (tag ω) ∂P)=∫ ω in {z | tag z=k},y ω ∂P)
    (g : K → ℝ) (gn : ∀ k,0≤g k) :
    (∫ ω,g (tag ω)*|x (tag ω)| ∂P)≤∫ ω,g (tag ω)*|y ω| ∂P := by
  let s (k : K) := if 0≤x k then g k else -g k
  have l (k) : g k*|x k|=s k*x k := by
    by_cases sign : 0≤x k
    · simp [s,sign,abs_of_nonneg sign]
    · simp [s,sign,abs_of_neg (lt_of_not_ge sign)]
  have bound (ω) : s (tag ω)*y ω≤g (tag ω)*|y ω| := by
    by_cases sign : 0≤x (tag ω)
    · simp only [s,if_pos sign]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (gn _)
    · simp only [s,if_neg sign,neg_mul,←mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) (gn _)
  simp_rw [l]
  rw [finite_prefix_test_transfer P tag (fun ω => x (tag ω)) y same s]
  exact integral_mono Integrable.of_finite Integrable.of_finite bound
end GTAll.Path
