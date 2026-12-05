import GTAll.EnumerationCanonicalIntensity
import GTAll.EnumerationCanonicalLogLower
namespace GTAll.Enumeration
open Finset MeasureTheory Real GTAll.Clocks GTAll.Pairing GTAll.GraphPorts
open scoped Classical

/-- The lower side of the manuscript's logarithmic estimate on an
arbitrary residual list, uniformly for 640 Δ² ≤ L. -/
theorem original_pairing_log_lower_at_printed_order {E V : Type*} [Fintype E] [LinearOrder E]
    [Fintype V] [LinearOrder V] [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)]
    [DiscreteMeasurableSpace (Perfect E)] (owner : E → V) {Δ : ℕ} (one : 1≤Δ)
    (maximum : ∀ v,Fintype.card (Port owner v)≤Δ) (sparse : 640*Δ^2≤Fintype.card E) :
    let L := (Fintype.card E:ℝ)
    let ν := (∑ v : V,((Fintype.card (Port owner v)).descFactorial 2:ℝ))/L
    let p := (PMF.uniformOfFintype (Perfect E)).toMeasure.real {f : Perfect E | SimpleEnds owner f.val}
    0<p ∧ -ν/2-ν^2/4-2022*(Δ:ℝ)^4/L≤log p := by
  intro L ν p
  have oneSq := Nat.one_le_pow 2 Δ one
  have many : 6≤Fintype.card E := by omega
  have cap (x : E) : (ports owner x).card≤Δ := by
    have eq : ports owner x=univ.filter (fun y => owner y=owner x) := by
      ext y; simp only [ports,mem_filter,mem_univ,true_and]
    rw [eq]
    simpa only [Port,Fintype.card_subtype] using maximum (owner x)
  obtain ⟨positive,lower⟩ := canonical_pairing_log_lower owner one cap sparse
  rw [canonical_price_is_defect_intensity owner many] at lower
  have pay := (abs_le.mp (physical_defect_intensity_error owner Δ one many maximum)).2
  have widen : 6*(Δ:ℝ)^3/L≤6*(Δ:ℝ)^4/L :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by exact_mod_cast one : 1≤(Δ:ℝ)) (by decide : 3≤4)) (by norm_num)) (by dsimp [L]; positivity)
  exact ⟨positive,by dsimp only [ν,L,p] at *; linear_combination lower + pay + widen⟩
end GTAll.Enumeration
