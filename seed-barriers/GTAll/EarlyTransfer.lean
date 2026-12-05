import GTAll.HistoryClock
import GTAll.HistoryScale

namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Clocks
open scoped Classical
set_option autoImplicit false

/-- The prescribed history comparison on the original uniform full matching
    versus its law conditioned on being simple. It applies to each event of
    the capped adaptive history and to the physical observation through h.
    The latter uses the consecutive exponential waiting innovations with the
    exact decreasing physical rate. The external law can include all initial
    seeds, thresholds and independent waiting data. -/
theorem early_history_transfer {E V Ω : Type*} [Fintype E] [DecidableEq E] [DecidableEq V] [MeasurableSpace Ω]
    [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) (D m n t : ℕ) {d h : ℝ} (d1 : 1≤d) (np : 0<n)
    (mass : (Fintype.card E:ℝ)=n*d) (degree : ∀ v,(ownerRow owner v).card≤D) (cap : (D:ℝ)≤2*d)
    (simple : (univ.filter (fun f : Perfect E => SimpleEnds owner f.val)).Nonempty)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (choose : Ω → ReserveRule E) (valid : ∀ ω l R,R.Nonempty → choose ω l R∈R)
    (small : 4*m≤Fintype.card E) (mp : 0<m) (mt : m≤t)
    (capTime : 4*Fintype.card E*h≤(m:ℝ))
    (first : Ω → Fin m → ℝ) (law : MeasurePreserving first μ (Measure.pi (fun _ : Fin m => lifetime)))
    (gap : Ω → ℕ → ℝ) (hazard : ∀ w i,gap w i.val=first w i/((Fintype.card E:ℝ)-1-2*(i.val:ℝ))) :
    let P := (PMF.uniformOfFinset (univ.filter (fun f : Perfect E => SimpleEnds owner f.val)) simple).toMeasure
    let Q := (PMF.uniformOfFinset (univ : Finset (Perfect E)) (simple.mono (subset_univ _))).toMeasure
    let r := fun ω => served (gap ω) t 0 h
    let C := 24*(m:ℝ)*d/n
    let c := 2*(Real.exp (-(1/2:ℝ))-1/2)^2
    0<c ∧
    (∀ e : Ω → List (E × E) → Prop,
      let A := {w : Ω × Perfect E | e w.1 (reveal (choose w.1) w.2 m [] univ)}
      MeasurableSet A → |(μ.prod P).real A-(μ.prod Q).real A|≤C) ∧
    (∀ e : Ω → List (E × E) → Prop,
      let A := {w : Ω × Perfect E | e w.1 (((reveal (choose w.1) w.2 t [] univ).reverse).take (r w.1))}
      MeasurableSet {w : Ω × Perfect E | r w.1≤m ∧ e w.1 (((reveal (choose w.1) w.2 m [] univ).reverse).take (r w.1))} →
      |(μ.prod P).real A-(μ.prod Q).real A|≤C+Real.exp (-c*m)) := by
  have room : 2*m≤Fintype.card E := by omega
  have cost := prescribed_history_rate d1 np mass cap small
  have prob := serviced_overflow μ m (Fintype.card E) t mp room h capTime first law gap hazard
  dsimp only
  refine ⟨(waiting_supply m mp).1,?_,?_⟩
  · intro e
    intro meas
    exact (conditioned_histories owner D degree μ choose valid simple m room e meas).trans cost
  · intro e
    intro meas
    exact (observed_cap owner D degree μ choose valid simple t m mt room _ prob e meas).trans (add_le_add_right cost _)
end GTAll.Enumeration
