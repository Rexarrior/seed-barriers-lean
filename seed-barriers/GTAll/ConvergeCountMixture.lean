import GTAll.ConditionOnOrdinaryCount
import GTAll.OrdinaryCountedVariance

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory Set
open Classical

/-- Sum conditional guarantees over the actual count partition. Null atoms
and counts outside the band need no conditional inequality. -/
theorem finite_count_mixture {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω)
    [IsProbabilityMeasure P] (index : Ω → I) (hm : ∀ i,MeasurableSet (index ⁻¹' {i}))
    (pass : I → Prop) (D : Set Ω) {v : ℝ} (vn : 0≤v)
    (each : ∀ i,pass i → 0<P.real (index ⁻¹' {i}) → (cond P (index ⁻¹' {i})).real D≤v) :
    P.real D≤ P.real {x | ¬pass (index x)}+v := by
  let A (i : I) := index ⁻¹' {i}
  let B := {x | ¬pass (index x)}
  let T (i : I) := if pass i then A i ∩ D else ∅
  have pieces (i : I) : P.real (T i)≤v*P.real (A i) := by
    by_cases hi : pass i
    · rw [show T i=A i∩D from if_pos hi]
      have eq := congrArg ENNReal.toReal (cond_mul_eq_inter (hm i) D P)
      change ((cond P (A i) D)*(P (A i))).toReal=P.real (A i∩D) at eq
      rw [ENNReal.toReal_mul] at eq
      rw [←eq]
      by_cases pos : 0<P.real (A i)
      · exact mul_le_mul_of_nonneg_right (each i hi pos) measureReal_nonneg
      · have z := le_antisymm (le_of_not_gt pos) (measureReal_nonneg (μ:=P) (s:=A i))
        change (cond P (A i)).real D*P.real (A i)≤v*P.real (A i)
        simp [z]
    · rw [show T i=∅ from if_neg hi,measureReal_empty]; positivity
  have mass : (∑ i,P.real (A i))=1 := by
    simpa [A] using sum_measureReal_preimage_singleton (μ:=P) (univ : Finset I) (fun i _ => hm i)
  have included : D⊆B∪⋃ i,T i := by
    intro x hx; by_cases hi : pass (index x)
    · right; exact mem_iUnion.mpr ⟨index x,by simpa [T,hi,A] using hx⟩
    · exact Or.inl hi
  apply (measureReal_mono (μ:=P) included).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add_left
  exact (measureReal_iUnion_fintype_le T).trans ((sum_le_sum (fun i _ => pieces i)).trans_eq (by rw [←mul_sum,mass,mul_one]))

/-- Scaled finite Chebyshev bound with a moving center; this theorem retains
the original random variable and a separate deterministic mean error. -/
theorem scaled_count_chebyshev {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → ℝ) (square : MemLp X 2 P) {n t b c v : ℝ} (np : 0<n) (tp : 0<t)
    (center : |(∫ x,X x ∂P)/n-c|≤b) (var : variance X P≤v*n^2) :
    P.real {x | b+t≤|X x/n-c|}≤v/t^2 := by
  let E := ∫ x,X x ∂P
  have sub : {x | b+t≤|X x/n-c|}⊆{x | n*t≤|X x-E|} := by
    intro x hx
    have tri := abs_sub_le (X x/n) (E/n) c
    change b+t≤|X x/n-c| at hx
    change n*t≤|X x-E|
    have large : t≤|(X x)/n-E/n| := by linarith
    rw [←sub_div,abs_div,abs_of_pos np,le_div_iff₀ np] at large
    linarith
  have tail := meas_ge_le_variance_div_sq square (mul_pos np tp)
  apply (measureReal_mono (μ:=P) sub).trans
  apply ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (div_nonneg (variance_nonneg _ _) (sq_nonneg _))).mp tail).trans
  exact (div_le_div_of_nonneg_right var (sq_nonneg _)).trans_eq (by field_simp; ring)

end GTAll.Quenched
