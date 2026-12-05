import GTAll.ConcentrationRows
import GTAll.ConcentrationMesh

namespace GTAll.Clocks

open Finset MeasureTheory

section
variable {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℕ) (ν : I → Measure ℕ)
variable [∀ i,IsProbabilityMeasure (ν i)] (S : Finset I)

noncomputable def inactiveProfile (u : ℝ) : ℝ :=
  ∑ i,∫ x,nonseedRow d S u i x ∂clockRowLaw (d i) (ν i)

theorem profile_lipschitz {u v D : ℝ} (hu : 0≤u) (hv : u≤v) (degree : ∀ i,(d i:ℝ)≤D) :
    inactiveProfile d ν S u-inactiveProfile d ν S v∈Set.Icc 0 (Fintype.card I*D^2*(v-u)) := by
  unfold inactiveProfile; rw [←sum_sub_distrib]
  have row (i : I) :
      (∫ x,nonseedRow d S u i x ∂clockRowLaw (d i) (ν i))-(∫ x,nonseedRow d S v i x ∂clockRowLaw (d i) (ν i))
        ∈Set.Icc 0 (D^2*(v-u)) := by
    by_cases h : i∈S
    · simpa [nonseedRow,h] using mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hv)
    · simp only [nonseedRow,h,if_false]
      have b := mean_inactive_lipschitz (d i) (ν i) hu hv
      exact ⟨b.1,b.2.trans (mul_le_mul_of_nonneg_right (by gcongr; exact degree i) (sub_nonneg.mpr hv))⟩
  constructor
  · exact sum_nonneg (fun i _ => (row i).1)
  · exact (sum_le_sum (s:=univ) (fun i _ => (row i).2)).trans_eq (by simp; ring)

theorem nonseed_antitone (w : ∀ i,(Fin (d i) → ℝ) × ℕ) :
    Antitone (fun u => ∑ i,nonseedRow d S u i (w i)) := by
  intro u v hv
  apply sum_le_sum
  intro i _
  by_cases h : i∈S <;> simp [nonseedRow,h]
  exact sub_nonneg.mp (inactive_decrement _ hv _).1

/-- Uniform fluctuation about the mean for this precise seed assignment.
    This controls only the independent-row summand in the stopped-queue lemma. -/
theorem fixed_seed_continuum [Nonempty I] {l r D e : ℝ} (hl : 0≤l) (hr : l≤r)
    (hD : 0<D) (he : 0<e) (degree : ∀ i,(d i:ℝ)≤D) (positive : ∀ i,∀ᵐ k ∂ν i,0<k) :
    let L := (Fintype.card I:ℝ)*D^2
    let N := ⌈4*(r-l)*L/e⌉₊+1
    (Measure.pi (fun i => clockRowLaw (d i) (ν i))).real
      {w | ∃ t∈Set.Icc l r,e+e/4 < |rowDeviation d ν S t w|}≤
      2*N*Real.exp (-(e^2)/(2*(varianceBudget d ν D (hitProb r)+D*e/3))) := by
  let L := (Fintype.card I:ℝ)*D^2
  have pos : 0<L := by dsimp [L]; positivity
  obtain ⟨g,bounds,bracket⟩ := concentration_mesh hr pos he
  apply (measureReal_mono (μ:=Measure.pi (fun i => clockRowLaw (d i) (ν i))) (s₂:=(⋃ k,{w | e≤|rowDeviation d ν S (g k) w|})) ?_).trans
    (fixed_seed_grid_bernstein d ν S g (fun k => ⟨hl.trans (bounds k).1,(bounds k).2⟩) hD he degree positive)
  rintro w ⟨t,ht,large⟩
  by_contra outside
  have good (k) : |rowDeviation d ν S (g k) w|≤e := by
    by_contra! h
    exact outside (Set.mem_iUnion.mpr ⟨k,h.le⟩)
  obtain ⟨i,j,left,right,mesh⟩ := bracket t ht
  have unit : L*(g j-g i)≤e/4 := by
    have m := (le_div_iff₀ (by positivity : 0<4*L)).mp mesh
    linarith
  have li := (profile_lipschitz d ν S (hl.trans (bounds i).1) left degree).2
  have ri := (profile_lipschitz d ν S (hl.trans ht.1) right degree).2
  have bl : inactiveProfile d ν S (g i)-inactiveProfile d ν S t≤e/4 :=
    li.trans ((mul_le_mul_of_nonneg_left (by linarith : t-g i≤g j-g i) pos.le).trans unit)
  have br : inactiveProfile d ν S t-inactiveProfile d ν S (g j)≤e/4 :=
    ri.trans ((mul_le_mul_of_nonneg_left (by linarith : g j-t≤g j-g i) pos.le).trans unit)
  exact (not_lt_of_ge (bracket_deviation left right (good i) (good j) (nonseed_antitone d S w) bl br)) large

end
end GTAll.Clocks
