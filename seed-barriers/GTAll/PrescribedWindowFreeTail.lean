import GTAll.QueueConcentration
import GTAll.PhysicalSigns

namespace GTAll.ClockMargins
open MeasureTheory Finset Set GTAll.Pairing GTAll.Clocks GTAll.ClockQueue

/-- Literal stopped physical free-end supremum on the original clocks, seeds and thresholds. -/
noncomputable def freeEndMaximum {n k : ℕ} [Nonempty (Fin (endCount k))] (deg : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i)))
    (r : ℝ) (z : (Finset (Fin n) × (Fin n → ℕ)) × (∀ i,Fin (deg i) → ℝ)) : ℝ :=
  let w := originalTime idx z.2
  let p := activePrefix (fun v => (idx v).1) z.1.2 z.1.1 k ∅ (priorityList (Tuple.sort w))
  let M := (endCount k:ℝ)
  sSup ((fun u => |(M-1-2*(ringsBy w p u:ℝ))-M*Real.exp (-2*u)|) '' Icc 0 (min r (finish w 0 p)))

/-- Second inequality of eq:pw-free, integrated over the very same exact seeds,
threshold labels and physical stub clocks. This is the actual supremum through
extinction including its endpoint. -/
theorem free_end_maximum_tail {n k : ℕ} [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (deg : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i))) (ν : Fin n → Measure ℕ)
    [∀ i,IsProbabilityMeasure (ν i)] (a : ℕ) (ha : a≤Fintype.card (Fin n)) {r e : ℝ} (rn : 0≤r) (ep : 0<e) :
    (inputLaw deg ν a ha).real {z | 1+e<freeEndMaximum deg idx r z} ≤
    2*Real.exp (-(e^2)/(2*(4*Real.exp (4*r)*(endCount k:ℝ)*r+2*Real.exp (2*r)*e/3))) := by
  let S := seeds a ha
  let R := Measure.pi ν
  let C := Measure.pi (fun i => Measure.pi (fun _ : Fin (deg i) => lifetime))
  let owner := fun v : Fin (endCount k) => (idx v).1
  let E (v : Finset (Fin n) × (Fin n → ℕ)) := {w : Fin (endCount k) → ℝ |
    let p := activePrefix owner v.2 v.1 k ∅ (priorityList (Tuple.sort w))
    ∃ u∈Icc 0 r,u≤finish w 0 p ∧ e+1< |((endCount k:ℝ)-1-2*(ringsBy w p u:ℝ))-(endCount k:ℝ)*Real.exp (-2*u)|}
  have law := original_law deg idx
  have pre (v) : C.real (originalTime idx ⁻¹' E v)≤(clockProduct (endCount k)).real (E v) :=
    ENNReal.toReal_mono (measure_ne_top _ _) ((Measure.le_map_apply law.aemeasurable (E v)).trans_eq
      (congrArg (fun μ : Measure (Fin (endCount k) → ℝ) => μ (E v)) law.map_eq))
  have pay := countable_mixture_bound (S.prod R) C (fun v => originalTime idx ⁻¹' E v)
    (fun v => (pre v).trans (physical_maximum k owner v.2 v.1 rn ep))
  apply (measureReal_mono (μ:=inputLaw deg ν a ha) ?_).trans pay
  rintro ⟨v,clocks⟩ big
  let w := originalTime idx clocks
  let p := activePrefix owner v.2 v.1 k ∅ (priorityList (Tuple.sort w))
  let f (u : ℝ) := |((endCount k:ℝ)-1-2*(ringsBy w p u:ℝ))-(endCount k:ℝ)*Real.exp (-2*u)|
  let A := f '' Icc 0 (min r (finish w 0 p))
  change 1+e<sSup A at big
  change ∃ u∈Icc 0 r,u≤finish w 0 p ∧ e+1<f u
  by_contra! never
  apply (not_le_of_gt big)
  by_cases non : A.Nonempty
  · apply csSup_le non
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨ur,ut⟩ := le_min_iff.mp hu.2
    simpa only [add_comm e 1] using never u ⟨hu.1,ur⟩ ut
  · rw [not_nonempty_iff_eq_empty.mp non,Real.sSup_empty]; linarith

end GTAll.ClockMargins
