import GTAll.EnumerationExactDefectMass
import GTAll.EnumerationInput

namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing GTAll.GraphPorts
open scoped Classical

/-- Count every physical loop at a vertex by its two oriented stubs. -/
noncomputable def loopCount {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (owner : E → V) (f : Perfect E) : ℝ :=
  (∑ v,∑ x : Port owner v,∑ y : Port owner v,if f.val x.val=y.val then (1:ℝ) else 0)/2

/-- Exact first moment of the physical loop count, including isolated vertices.
The leading ν/2 term in the logarithmic enumeration comes from this intensity. -/
theorem expected_loop_count {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) :
    let μ := (PMF.uniformOfFintype (Perfect E)).toMeasure
    (∫ f,loopCount owner f ∂μ) =
      (∑ v,((Fintype.card (Port owner v)).descFactorial 2:ℝ))/(2*((Fintype.card E-1:ℕ):ℝ)) := by
  classical
  intro μ
  let d v := Fintype.card (Port owner v)
  let N : ℝ := ((Fintype.card E-1:ℕ):ℝ)
  have cell (v : V) (x y : Port owner v) :
      (∫ f : Perfect E,if f.val x.val=y.val then (1:ℝ) else 0 ∂μ)=if y=x then 0 else 1/N := by
    by_cases same : y=x
    · subst y
      simp only [if_true]
      have moves (f : Perfect E) := f.property.moves x.val (mem_univ _)
      simp [moves]
    · have diff : x.val≠y.val := fun h => same (Subtype.ext h.symm)
      have eq := exact_single_pair (E:=E) diff
      rw [←integral_indicator_one MeasurableSet.of_discrete] at eq
      simpa [Set.indicator_apply,same,N,μ] using eq
  have count (v : V) (x : Port owner v) :
      (∑ y : Port owner v,if y=x then (0:ℝ) else 1/N)=((d v-1:ℕ):ℝ)/N := by
    rw [←sum_erase_add _ _ (mem_univ x)]
    simp only [if_true,add_zero]
    calc _ = ∑ _y ∈ univ.erase x,1/N :=
           sum_congr rfl (fun y hy => if_neg (ne_of_mem_erase hy))
         _ = _ := by simp [d,div_eq_mul_inv,card_erase_of_mem]
  simp only [loopCount,integral_div,integral_finset_sum _ (fun _ _ => Integrable.of_finite),cell,count]
  have row (v : V) : (∑ _x : Port owner v,((d v-1:ℕ):ℝ)/N)=((d v).descFactorial 2:ℝ)/N := by
    simp [d,Nat.descFactorial_succ,div_eq_mul_inv]
    ring
  calc
    _ = (∑ v,((d v).descFactorial 2:ℝ)/N)/2 := by
      congr 1
      apply sum_congr rfl
      intro v _
      rw [←row v]
    _ = _ := by rw [←sum_div]; dsimp only [d,N]; ring

end GTAll.Enumeration
