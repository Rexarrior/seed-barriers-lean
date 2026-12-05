import GTAll.PrivateAverage
import GTAll.LayerCost

namespace GTAll.Revealment

open Finset MeasureTheory
variable {ι Ω α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def addressProbability (p : ι → ℝ) (μ : Measure Ω) (T : Ω → Tree ι α) (i : ι) :=
  joint p μ (fun b v => if i∈((T v).run b).1 then 1 else 0)

/-- Supremum on a finite index set with the empty-index convention built in. -/
noncomputable def revealment (p : ι → ℝ) (μ : Measure Ω) (T : Ω → Tree ι α) :=
  (insert (0:ℝ) (univ.image (addressProbability p μ T))).max' (by simp)

theorem revealment_nonneg (p : ι → ℝ) (μ : Measure Ω) (T : Ω → Tree ι α) :
    0≤revealment p μ T := le_max' _ _ (mem_insert_self _ _)

theorem address_le (p : ι → ℝ) (μ : Measure Ω) (T : Ω → Tree ι α) (i : ι) :
    addressProbability p μ T i≤revealment p μ T :=
  le_max' _ _ (mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,rfl⟩))

/-- Every real function of the queried subset takes finitely many values. -/
theorem finite_lookup {I : Type*} [Fintype I] [DecidableEq I] (J : Ω → I)
    (hm : ∀ i,MeasurableSet {v | J v=i}) (f : I → ℝ) : MemLp (fun v => f (J v)) 2 μ := by
  have q (i : I) : MemLp ({v | J v=i}.indicator (fun _ : Ω => f i)) 2 μ := (memLp_const _).indicator (hm _)
  have eq (v : Ω) : (∑ i,({v | J v=i}.indicator (fun _ : Ω => f i)) v)=f (J v) := by
    simp [Set.indicator_apply]
  simpa only [eq] using memLp_finset_sum univ (fun i _ => q i)

theorem touched_probability (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1)
    (T : Ω → Tree ι α) (hm : ∀ b A,MeasurableSet {v | ((T v).run b).1=A}) (A : Finset ι) :
    joint p μ (fun b v => if Disjoint A ((T v).run b).1 then 0 else 1)≤A.card*revealment p μ T := by
  let J := fun (b : Bits ι) (v : Ω) => ((T v).run b).1
  let hit (b : Bits ι) (v : Ω) (i : ι) : ℝ := if i∈J b v then 1 else 0
  have hint (b : Bits ι) (i : ι) : Integrable (fun v => hit b v i) μ :=
    (finite_lookup (J b) (hm b) (fun S => if i∈S then 1 else 0)).integrable one_le_two
  have ub (b : Bits ι) (v : Ω) : (if Disjoint A (J b v) then 0 else 1 : ℝ)≤∑ i∈A,hit b v i := by
    by_cases dis : Disjoint A (J b v)
    · rw [if_pos dis]; apply sum_nonneg; intro i _; simp [hit]; split <;> norm_num
    · obtain ⟨i,ha,hi⟩ := not_disjoint_iff.mp dis
      rw [if_neg dis]
      exact (show (1:ℝ)=hit b v i by simp [hit,hi]) ▸
        single_le_sum (fun k _ => by dsimp [hit]; split <;> norm_num) ha
  have mono (b : Bits ι) := integral_mono (μ:=μ)
    ((finite_lookup (J b) (hm b) (fun S => if Disjoint A S then (0:ℝ) else 1)).integrable one_le_two)
    (integrable_finset_sum A (fun i _ => hint b i)) (ub b)
  have eq (b : Bits ι) := integral_finset_sum (μ:=μ) A (fun i _ => hint b i)
  simp_rw [eq] at mono
  apply (expect_mono p hp mono).trans
  simp only [expect,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i∈A,revealment p μ T := sum_le_sum (fun i _ => address_le p μ T i)
    _ = _ := by simp

end GTAll.Revealment
