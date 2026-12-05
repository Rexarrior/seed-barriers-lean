import GTAll.RankOutputs

set_option autoImplicit false

namespace GTAll.HitTimes
open scoped Classical
open Finset Fintype MeasureTheory GTAll.Marks Set
open scoped ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

noncomputable def erParameter (ν : Measure ℕ) (μ : Measure Bool) (t : ℕ) :=
  (ν.prod (binomLaw (Fin t) μ)).real {z | z.1≤z.2}

noncomputable def centeredCount (S : Finset V) (ν : Measure ℕ) (μ : Measure Bool) (t : ℕ)
    (z : (V → ℕ) × Innovations n V) : ℝ :=
  (lastingCount S z.1 (fullTape S z.1 z.2) t:ℝ)-(Fintype.card {v // v∉S}:ℝ)*erParameter ν μ t

theorem finite_physical_maximum (S : Finset V) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (H : ℕ) {e : ℝ} (ep : 0<e) :
    let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
    let A := {w | ∃ t≤H,e< |centeredCount S ν μ t w|}
    P.real A≤16*Fintype.card V*erParameter ν μ H/e^2 ∧ P.real A≤8*Fintype.card V/e^2 := by
  classical
  let I := {v // v∉S}
  let b := categoryLaw H ν μ
  let p := fun x => b.real {x}
  let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
  let J := Measure.pi (fun _ : I => b)
  let U := {y : I → Fin (H+2) | ∃ t≤H,e< |aggregate p (rankSet H t) y|}
  have oid (w : (V → ℕ) × Innovations n V) (t) (ht : t≤H) :
      aggregate p (rankSet H t) (categories S H w)=centeredCount S ν μ t w := by
    rw [aggregate_count,category_count S H t ht,rank_parameter ht ν μ]; rfl
  have pre : {w : (V → ℕ) × Innovations n V | ∃ t≤H,e< |centeredCount S ν μ t w|}=
      categories S H ⁻¹' U := by
    ext w; constructor <;> rintro ⟨t,ht,h⟩
    · exact ⟨t,ht,(oid w t ht).symm ▸ h⟩
    · exact ⟨t,ht,oid w t ht ▸ h⟩
  have law := categories_law (n:=n) S H ν μ
  have eq : P.real (categories S H ⁻¹' U)=J.real U := congrArg ENNReal.toReal (law.measure_preimage U.to_countable.measurableSet.nullMeasurableSet)
  have bound := rank_probability (I:=I) b (rankSet H) (rank_sets_mono H) H ep
  have card : (Fintype.card I:ℝ)≤Fintype.card V := by exact_mod_cast Fintype.card_le_of_injective _ (Subtype.val_injective (p:=fun v => v∉S))
  have q : 0≤erParameter ν μ H := measureReal_nonneg
  dsimp only
  rw [pre,eq]
  constructor
  · apply bound.1.trans
    rw [rank_parameter le_rfl ν μ]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left card (by norm_num)) q) (sq_nonneg _)
  · exact bound.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left card (by norm_num)) (sq_nonneg _))

/-- Equation (fm-er-maximal) on the manuscript's actual, infinitely
    extended adaptive graph coupling, at a fixed seed assignment. -/
theorem er_empirical_maximal (S : Finset V) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (u : ℕ) {e : ℝ} (ep : 0<e) :
    let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
    P.real {w | ∃ t≤u,e< |centeredCount S ν μ t w|}≤16*Fintype.card V*erParameter ν μ u/e^2 ∧
      P.real {w | ∃ t,e< |centeredCount S ν μ t w|}≤8*Fintype.card V/e^2 := by
  let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
  let A := fun H : ℕ => {w : (V → ℕ) × Innovations n V | ∃ t≤H,e< |centeredCount S ν μ t w|}
  let c := (8*Fintype.card V:ℝ)/e^2
  have cp : 0≤c := by dsimp [c]; positivity
  have bound (H : ℕ) : P (A H)≤ENNReal.ofReal c := by
    rw [←ofReal_measureReal (μ:=P) (s:=A H)]
    exact ENNReal.ofReal_le_ofReal (finite_physical_maximum S ν μ H ep).2
  have mono : Monotone A := by
    rintro a b le w ⟨t,ht,h⟩; exact ⟨t,ht.trans le,h⟩
  refine ⟨(finite_physical_maximum S ν μ u ep).1,?_⟩
  have union : {w : (V → ℕ) × Innovations n V | ∃ t,e< |centeredCount S ν μ t w|}=⋃ H,A H := by
    ext w; constructor
    · rintro ⟨t,h⟩; exact mem_iUnion.mpr ⟨t,t,le_rfl,h⟩
    · rintro h; obtain ⟨_,t,_,h⟩ := mem_iUnion.mp h; exact ⟨t,h⟩
  rw [union]
  have b : P (⋃ H,A H)≤ENNReal.ofReal c := (mono.measure_iUnion).le.trans (iSup_le bound)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top b).trans_eq (ENNReal.toReal_ofReal cp)

end GTAll.HitTimes
