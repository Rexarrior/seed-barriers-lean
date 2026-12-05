import GTAll.SeedTail
import GTAll.ConcentrationContinuum

namespace GTAll.Clocks

open MeasureTheory Finset GTAll.SeedDraw
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def rowMean (d : I → ℕ) (ν : I → Measure ℕ) (u : ℝ) (i : I) :=
  ∫ x,inactiveEnds (d i) u x ∂clockRowLaw (d i) (ν i)

noncomputable def meanProfile (d : I → ℕ) (ν : I → Measure ℕ) (a : ℕ) (u : ℝ) :=
  (1-a/(Fintype.card I:ℝ))*∑ i,rowMean d ν u i

variable (d : I → ℕ) (ν : I → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]

omit [Fintype I] [DecidableEq I] in
theorem row_mean_range (u : ℝ) (i : I) : rowMean d ν u i∈Set.Icc 0 (d i:ℝ) := by
  constructor
  · exact integral_nonneg (fun x => (inactive_range _ _ x).1)
  · simpa using integral_mono (inactive_integrable (d i) u (ν i)) (integrable_const (μ:=clockRowLaw (d i) (ν i)) (d i:ℝ))
      (fun x => (inactive_range _ _ x).2)

omit [∀ i,IsProbabilityMeasure (ν i)] in
theorem complement_profile (S : Finset I) (u : ℝ) :
    inactiveProfile d ν S u=(∑ i,rowMean d ν u i)-(∑ i∈S,rowMean d ν u i) := by
  unfold inactiveProfile
  have id (i : I) : (∫ x,nonseedRow d S u i x ∂clockRowLaw (d i) (ν i))=
      rowMean d ν u i-(if i∈S then rowMean d ν u i else 0) := by
    by_cases h : i∈S <;> simp [rowMean,nonseedRow,h]
  simp_rw [id]; rw [sum_sub_distrib,sum_ite_mem,univ_inter]

theorem seed_profile_tail [MeasurableSpace (Finset I)] [DiscreteMeasurableSpace (Finset I)]
    {D e : ℝ} (hD : 0<D) (he : 0<e) (degree : ∀ i,(d i:ℝ)≤D) (u : ℝ)
    {a : ℕ} (ap : 0<a) (ha : a≤Fintype.card I) :
    (seeds a ha).real {S | e≤|inactiveProfile d ν S u-meanProfile d ν a u|}≤
    2*Real.exp (-(e^2)/(2*a*D^2)) := by
  have id (S : Finset I) : inactiveProfile d ν S u-meanProfile d ν a u=
      -((∑ i∈S,rowMean d ν u i)-a*avg univ (rowMean d ν u)) := by
    rw [complement_profile]; unfold meanProfile avg; rw [card_univ]; ring
  simp_rw [id,abs_neg]
  exact sample_azuma _ hD he (fun i => ⟨(row_mean_range d ν u i).1,(row_mean_range d ν u i).2.trans (degree i)⟩) ap ha

omit [∀ i,IsProbabilityMeasure (ν i)] in
theorem all_seed_error_zero [MeasurableSpace (Finset I)] [DiscreteMeasurableSpace (Finset I)]
    (u : ℝ) {e : ℝ} (he : 0<e) :
    (seeds (Fintype.card I) le_rfl).real {S | e≤|inactiveProfile d ν S u-meanProfile d ν (Fintype.card I) u|}=0 := by
  classical
  rw [seed_mass]
  rw [←card_univ (α:=I),powersetCard_self]
  have eq : meanProfile d ν (univ:Finset I).card u=0 := by
    by_cases hn : Fintype.card I=0
    · have empty := Fintype.card_eq_zero_iff.mp hn
      letI := empty
      simp [meanProfile]
    · simp [meanProfile,hn]
  unfold avg
  rw [sum_singleton]
  have none : ¬e≤|inactiveProfile d ν univ u-meanProfile d ν (univ:Finset I).card u| := by
    rw [eq,complement_profile,sub_self,sub_zero,abs_zero]; exact not_le.mpr he
  simp only [Set.mem_setOf_eq,if_neg none,zero_div]

end GTAll.Clocks
