import GTAll.SeedNesting
import GTAll.ConditionedGraphEvents

namespace GTAll.SeedCoupling
open Finset MeasureTheory
set_option autoImplicit false

/-- Monotone comparison for the actual uniform seed laws and an independent
    environment that may contain both an entire graph and all threshold labels. -/
theorem nested_event {n a b : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ha : a≤n) (hb : b≤n) (ab : a≤b)
    (bad : Finset (Fin n) → Ω → Prop) (good : ∀ A B,A⊆B → ∀ w,bad A w → bad B w) :
    ((GTAll.Clocks.seeds (V:=Fin n) a (by simpa using ha)).prod P).real {z | bad z.1 z.2}≤
      ((GTAll.Clocks.seeds (V:=Fin n) b (by simpa using hb)).prod P).real {z | bad z.1 z.2} := by
  classical
  let π := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
  have law {j : ℕ} (hj : j≤n) : MeasurePreserving (fun z : Equiv.Perm (Fin n) × Ω => (segment hj z.1,z.2))
      (π.prod P) ((GTAll.Clocks.seeds (V:=Fin n) j (by simpa using hj)).prod P) :=
    (MeasurePreserving.prod (g:=id) (f:=segment hj) ⟨measurable_of_countable _,segment_law hj⟩ (MeasurePreserving.id P))
  let A := {z : Finset (Fin n) × Ω | bad z.1 z.2}
  have eq {j : ℕ} (hj : j≤n) :
      ((GTAll.Clocks.seeds (V:=Fin n) j (by simpa using hj)).prod P).real A=
        (π.prod P).real {z | bad (segment hj z.1) z.2} :=
    (congrArg ENNReal.toReal ((law hj).measure_preimage A.to_countable.measurableSet.nullMeasurableSet)).symm
  rw [show {z : Finset (Fin n) × Ω | bad z.1 z.2}=A from rfl,eq ha,eq hb]
  exact measureReal_mono (fun z h => good _ _ (segment_nested ha hb ab z.1) z.2 h)

/-- The reversed comparison is needed for the lower tail of the active count
    and the upper tail of the inactive count, jointly for the same closure. -/
theorem nested_event_down {n a b : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ha : a≤n) (hb : b≤n) (ab : a≤b)
    (bad : Finset (Fin n) → Ω → Prop) (ant : ∀ A B,A⊆B → ∀ w,bad B w → bad A w) :
    ((GTAll.Clocks.seeds (V:=Fin n) b (by simpa using hb)).prod P).real {z | bad z.1 z.2}≤
      ((GTAll.Clocks.seeds (V:=Fin n) a (by simpa using ha)).prod P).real {z | bad z.1 z.2} := by
  classical
  let A := {z : Finset (Fin n) × Ω | bad z.1 z.2}
  have h := nested_event P ha hb ab (fun s w => ¬bad s w) (fun s t st w ns h => ns (ant s t st w h))
  let Pa := (GTAll.Clocks.seeds (V:=Fin n) a (by simpa using ha)).prod P
  let Pb := (GTAll.Clocks.seeds (V:=Fin n) b (by simpa using hb)).prod P
  change Pa.real Aᶜ≤Pb.real Aᶜ at h
  rw [measureReal_compl A.to_countable.measurableSet,measureReal_compl A.to_countable.measurableSet,
    measureReal_univ_eq_one,measureReal_univ_eq_one] at h
  change Pb.real A≤Pa.real A
  linarith

end GTAll.SeedCoupling
