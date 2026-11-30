import GTAll.EnumerationCanonicalObstructions
import GTAll.EnumerationSharpAvoidance
import GTAll.NeighbourCost
namespace GTAll.Enumeration
open Finset MeasureTheory Real GTAll.Clocks GTAll.Pairing
open scoped Classical

theorem exact_price_bounds {E V : Type*} [Fintype E] (owner : E → V) (many : 6≤Fintype.card E)
    (i : DefectIndex E) : 0≤exactWitnessPrice owner i ∧ exactWitnessPrice owner i≤defectCost owner i ∧
      exactWitnessPrice owner i≤2/(Fintype.card E:ℝ) := by
  have L : 6≤(Fintype.card E:ℝ) := by exact_mod_cast many
  have lp : 0<(Fintype.card E:ℝ) := by linarith
  by_cases valid : admissible owner i
  · rcases i with j | j
    · simp only [exactWitnessPrice,defectCost,if_pos valid]
      have t : 1/((Fintype.card E:ℝ)-1)≤2/(Fintype.card E:ℝ) :=
        (div_le_div_iff₀ (by linarith) lp).mpr (by linarith)
      exact ⟨div_nonneg zero_le_one (by linarith),t,t⟩
    · simp only [exactWitnessPrice,defectCost,if_pos valid]
      have pos : 0<((Fintype.card E:ℝ)-3)*((Fintype.card E:ℝ)-1) := mul_pos (by linarith) (by linarith)
      have t : 1/(((Fintype.card E:ℝ)-3)*((Fintype.card E:ℝ)-1))≤4/(Fintype.card E:ℝ)^2 := by
        apply (div_le_div_iff₀ pos (sq_pos_of_pos lp)).mpr
        nlinarith only [mul_nonneg (by linarith : 0≤(Fintype.card E:ℝ)-6) (by linarith : 0≤3*(Fintype.card E:ℝ)+2),L]
      exact ⟨(div_nonneg zero_le_one pos.le),t,t.trans ((div_le_div_iff₀ (sq_pos_of_pos lp) lp).mpr
        (by nlinarith only [mul_nonneg lp.le (by linarith : 0≤(Fintype.card E:ℝ)-2)]))⟩
  · simp [exactWitnessPrice,defectCost,valid,lp.le,div_nonneg (by norm_num : (0:ℝ)≤2) lp.le]

/-- Sharp one-sided log bound, expressed using the exact sum over canonical
physical loop and parallel-pair candidates. The additive remainder is O(Δ⁴/L)
uniformly, also when this expected number of defects diverges. -/
theorem canonical_pairing_log_lower {E V : Type*} [Fintype E] [LinearOrder E] [LinearOrder V]
    [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) {Δ : ℕ} (one : 1≤Δ) (maxdeg : ∀ x,(ports owner x).card≤Δ)
    (sparse : 640*Δ^2≤Fintype.card E) :
    let L := (Fintype.card E:ℝ)
    let intensity := ∑ i∈canonicalWitnesses owner,exactWitnessPrice owner i
    let p := (PMF.uniformOfFintype (Perfect E)).toMeasure.real {f : Perfect E | SimpleEnds owner f.val}
    0<p ∧ -intensity-2016*(Δ:ℝ)^4/L≤log p := by
  intro L intensity p
  let μ := (PMF.uniformOfFintype (Perfect E)).toMeasure
  have d : 1≤(Δ:ℝ) := by exact_mod_cast one
  have natle := Nat.one_le_pow 2 Δ one
  have many : 6≤Fintype.card E := by omega
  have np : 0<Fintype.card E := by omega
  have big : 640*(Δ:ℝ)^2≤L := by dsimp only [L]; exact_mod_cast sparse
  have lp : 0<L := by dsimp only [L]; exact_mod_cast np
  have d2 : (Δ:ℝ)≤(Δ:ℝ)^2 := by nlinarith only [mul_nonneg (by linarith : 0≤(Δ:ℝ)) (sub_nonneg.mpr d)]
  let δ := 80*(Δ:ℝ)^2/L
  let η := 2/L
  have dc : δ≤1/8 := (div_le_iff₀ lp).mpr (by linarith only [big])
  have hc : η≤1/8 := (div_le_iff₀ lp).mpr (by linarith only [big,d2,d])
  have price := exact_price_bounds owner many
  have nb (i) : (∑ j∈nearDefects owner i,exactWitnessPrice owner j)≤δ :=
    (sum_le_sum fun j _ => (price j).2.1).trans ((local_cost owner maxdeg np i).trans
      (div_le_div_of_nonneg_right (by linarith only [d2]) lp.le))
  have prob := sharp_avoidance_exponential μ (defect owner) (nearDefects owner) (exactWitnessPrice owner)
    (fun i => (price i).1) (δ:=δ) (η:=η) (by dsimp [δ]; positivity) dc (fun i => (price i).2.2) hc nb
    (fun i T _ disj => matching_atom_exact_upper owner many i T disj) (canonicalWitnesses owner)
  have eq : avoids (defect owner) (canonicalWitnesses owner)={f : Perfect E | SimpleEnds owner f.val} :=
    Set.ext (avoids_canonical_iff_simple owner)
  rw [eq] at prob
  change exp (-(1+4*δ+8*η)*intensity)≤p at prob
  have pp := (exp_pos _).trans_le prob
  have cap : intensity≤6*(Δ:ℝ)^2 :=
    (sum_le_sum fun i _ => (price i).2.1).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => cost_nonneg owner i)).trans
        ((total_cost owner maxdeg np).trans (by linarith only [d2])))
  have nn : 0≤4*δ+8*η := by dsimp only [δ,η]; positivity
  have priceCap := mul_le_mul_of_nonneg_left cap nn
  have cost : (4*δ+8*η)*intensity≤2016*(Δ:ℝ)^4/L := by
    apply priceCap.trans
    dsimp only [δ,η]
    rw [show (4*(80*(Δ:ℝ)^2/L)+8*(2/L))*(6*(Δ:ℝ)^2)=(1920*(Δ:ℝ)^4+96*(Δ:ℝ)^2)/L by ring]
    apply div_le_div_of_nonneg_right _ lp.le
    have m := pow_le_pow_right₀ d (by decide : 2≤4)
    linarith only [m]
  exact ⟨pp,(by linarith only [(le_log_iff_exp_le pp).mpr prob,cost])⟩
end GTAll.Enumeration
