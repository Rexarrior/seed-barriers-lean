import GTAll.EnumerationDoubleConditionalLower
import GTAll.EnumerationLoopConditionalLower
import GTAll.EnumerationAvoidanceUpper
import GTAll.EnumerationSharpPhysicalLogLower
namespace GTAll.Enumeration
open Finset MeasureTheory Real GTAll.Clocks GTAll.Pairing GTAll.GraphPorts
open scoped Classical

/-- Accumulate lower conditional hazards for every canonical loop and
double, with the same history as in the lower simplicity bound. -/
theorem original_pairing_log_upper_at_printed_order {E V : Type*} [Fintype E] [LinearOrder E]
    [Fintype V] [LinearOrder V] [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)]
    [DiscreteMeasurableSpace (Perfect E)] (owner : E → V) {Δ : ℕ} (one : 1≤Δ)
    (maximum : ∀ v,Fintype.card (Port owner v)≤Δ) (sparse : 2560*Δ^2≤Fintype.card E) :
    let L := (Fintype.card E:ℝ)
    let ν := (∑ v : V,((Fintype.card (Port owner v)).descFactorial 2:ℝ))/L
    let p := (PMF.uniformOfFintype (Perfect E)).toMeasure.real {f : Perfect E | SimpleEnds owner f.val}
    log p ≤ -ν/2-ν^2/4+654*(Δ:ℝ)^4/L := by
  intro L ν p
  let W := canonicalWitnesses owner
  let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
  let intensity := ∑ i∈W,exactWitnessPrice owner i
  let δ := 108*(Δ:ℝ)^2/L
  have oneSq := Nat.one_le_pow 2 Δ one
  have many : 6≤Fintype.card E := by omega
  have lp : 0<L := by dsimp only [L]; exact_mod_cast (by omega : 0<Fintype.card E)
  have six : (6:ℝ)≤L := by dsimp only [L]; exact_mod_cast many
  have lm : 0<L-1 := by linarith only [six]
  have d1 : 1≤(Δ:ℝ) := by exact_mod_cast one
  have cap (x : E) : (ports owner x).card≤Δ := by
    have eq : ports owner x=univ.filter (fun y => owner y=owner x) := by
      ext y; simp only [ports,mem_filter,mem_univ,true_and]
    rw [eq]
    simpa only [Port,Fintype.card_subtype] using maximum (owner x)
  have atom (T : Finset (DefectIndex E)) (sub : T⊆W) (i : DefectIndex E) (hi : i∈W) (outside : i∉T) :
      ((1-δ)*exactWitnessPrice owner i)*P.real (avoids (defect owner) T)≤P.real (defect owner i∩avoids (defect owner) T) := by
    have valid := (mem_filter.mp hi).2.1
    rcases i with ⟨x,y⟩ | ⟨⟨a,x⟩,⟨b,y⟩⟩
    · have base := canonical_loop_conditional_lower owner one cap sparse (mem_filter.mp hi).2.2 valid.2 T sub outside
      simp only [exactWitnessPrice,if_pos valid,mul_one_div]
      apply le_trans _ base
      apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
      apply div_le_div_of_nonneg_right _ lm.le
      exact sub_le_sub_left (div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (Δ:ℝ)] : 24*(Δ:ℝ)^2≤108*(Δ:ℝ)^2) lp.le) _
    · have base := canonical_double_conditional_lower owner one cap sparse hi T sub outside
      simpa only [exactWitnessPrice,if_pos valid,mul_one_div] using base
  have upper := avoidance_upper_from_conditional_lower P (defect owner) (fun _ => MeasurableSet.of_discrete) W
    (fun i => (1-δ)*exactWitnessPrice owner i) atom
  have clean : avoids (defect owner) W={f : Perfect E | SimpleEnds owner f.val} := Set.ext (avoids_canonical_iff_simple owner)
  rw [clean,←mul_sum] at upper
  change p≤exp (-((1-δ)*intensity)) at upper
  have lower := original_pairing_log_lower_at_printed_order owner one maximum (by omega)
  have logp := (log_le_iff_le_exp lower.1).mpr upper
  have costs := exact_price_bounds owner many
  have sq : (Δ:ℝ)≤(Δ:ℝ)^2 := by nlinarith only [mul_nonneg (Nat.cast_nonneg Δ) (sub_nonneg.mpr d1)]
  have count : intensity≤6*(Δ:ℝ)^2 :=
    (sum_le_sum fun i _ => (costs i).2.1).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => cost_nonneg owner i)).trans
        ((total_cost owner cap (by omega)).trans (by linarith only [sq])))
  have paid : δ*intensity≤648*(Δ:ℝ)^4/L :=
    (mul_le_mul_of_nonneg_left count (by dsimp only [δ]; positivity)).trans_eq (by dsimp only [δ]; ring)
  have price := (abs_le.mp (physical_defect_intensity_error owner Δ one many maximum)).1
  rw [←canonical_price_is_defect_intensity owner many] at price
  change -(6*(Δ:ℝ)^3/L) ≤ intensity-ν/2-ν^2/4 at price
  have widen := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ d1 (by decide : 3≤4)) (by norm_num : (0:ℝ)≤6)) lp.le
  linear_combination logp + paid + price + widen

/-- Uniform finite two-sided version of the residual pairing logarithm.
Both inequalities and positivity are derived on the original matching law. -/
theorem original_pairing_two_sided_log_error {E V : Type*} [Fintype E] [LinearOrder E]
    [Fintype V] [LinearOrder V] [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)]
    [DiscreteMeasurableSpace (Perfect E)] (owner : E → V) {Δ : ℕ} (one : 1≤Δ)
    (maximum : ∀ v,Fintype.card (Port owner v)≤Δ) (sparse : 2560*Δ^2≤Fintype.card E) :
    let L := (Fintype.card E:ℝ)
    let ν := (∑ v : V,((Fintype.card (Port owner v)).descFactorial 2:ℝ))/L
    let p := (PMF.uniformOfFintype (Perfect E)).toMeasure.real {f : Perfect E | SimpleEnds owner f.val}
    0<p ∧ |log p+ν/2+ν^2/4|≤2022*(Δ:ℝ)^4/L := by
  intro L ν p
  obtain ⟨pos,lower⟩ := original_pairing_log_lower_at_printed_order owner one maximum (by omega)
  have upper := original_pairing_log_upper_at_printed_order owner one maximum sparse
  change -ν/2-ν^2/4-2022*(Δ:ℝ)^4/L≤log p at lower
  change log p≤ -ν/2-ν^2/4+654*(Δ:ℝ)^4/L at upper
  refine ⟨pos,abs_le.mpr ⟨by linarith only [lower],?_⟩⟩
  have large := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (654:ℝ)≤2022)
    (pow_nonneg (Nat.cast_nonneg Δ) 4)) (show 0≤L from Nat.cast_nonneg _)
  linarith only [upper,large]
end GTAll.Enumeration
