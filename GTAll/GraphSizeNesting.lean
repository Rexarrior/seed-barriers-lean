import GTAll.ClockClosureTails
import GTAll.NestedGraphTail

namespace GTAll.ClockMargins
open MeasureTheory Finset GTAll.GraphPorts GTAll.SeedCoupling GTAll.Clocks
set_option autoImplicit false
variable {n k : ℕ} {deg : Fin n → ℕ} (ν : Fin n → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i)))
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
    [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))]

/-- Nesting for both cardinal tests in the actual simple-graph product law. -/
theorem graph_size_nesting {a b : ℕ} (ab : a≤b) (ha : a≤Fintype.card (Fin n)) (hb : b≤Fintype.card (Fin n)) (x y z : ℝ) :
    let T := fun w : (Finset (Fin n) × (Fin n → ℕ)) × DegreeGraphs (fun e => (idx e).1) =>
      ((graphTerminal w.2.val w.1.2 w.1.1).card:ℝ)
    (graphLaw deg ν idx a ha).real {w | x<T w}≤(graphLaw deg ν idx b hb).real {w | x<T w} ∧
    (graphLaw deg ν idx b hb).real {w | y<(n:ℝ)-T w ∨ T w<z}≤(graphLaw deg ν idx a ha).real {w | y<(n:ℝ)-T w ∨ T w<z} := by
  classical
  letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  haveI : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := inferInstance
  let R := Measure.pi ν
  let G := (PMF.uniformOfFintype (DegreeGraphs (fun e => (idx e).1))).toMeasure
  let t := fun (s : Finset (Fin n)) (w : (Fin n → ℕ) × DegreeGraphs (fun e => (idx e).1)) =>
    ((graphTerminal w.2.val w.1 s).card:ℝ)
  have mono (s b : Finset (Fin n)) (h : s⊆b) (w) : t s w≤t b w := by
    dsimp only [t,graphTerminal]
    exact_mod_cast card_le_card (GTAll.closure_mono w.2.val w.1 h)
  have eq {j : ℕ} (hj : j≤Fintype.card (Fin n)) (f : Finset (Fin n) → (Fin n → ℕ) × DegreeGraphs (fun e => (idx e).1) → Prop) :
      (graphLaw deg ν idx j hj).real {w | f w.1.1 (w.1.2,w.2)}=
      ((seeds j hj).prod (R.prod G)).real {w | f w.1 w.2} := by
    let A : Set (Finset (Fin n) × ((Fin n → ℕ) × DegreeGraphs (fun e => (idx e).1))) := {w | f w.1 w.2}
    exact congrArg ENNReal.toReal ((measurePreserving_prodAssoc (seeds j hj) R G).measure_preimage A.to_countable.measurableSet.nullMeasurableSet)
  dsimp only
  constructor
  · apply (eq ha (fun s w => x<t s w)).le.trans
    apply le_trans _ (eq hb (fun s w => x<t s w)).ge
    exact nested_event (R.prod G) (by simpa using ha) (by simpa using hb) ab (fun s w => x<t s w) (fun s b h w lt => lt.trans_le (mono s b h w))
  · let f := fun s w => y<(n:ℝ)-t s w ∨ t s w<z
    apply (eq hb f).le.trans
    apply le_trans _ (eq ha f).ge
    apply nested_event_down (R.prod G) (by simpa using ha) (by simpa using hb) ab f
    intro s b h w bad
    exact bad.imp (fun lt => lt.trans_le (sub_le_sub_left (mono s b h w) _)) (fun lt => (mono s b h w).trans_lt lt)

theorem decondition_tail {mass x y z : ℝ} (lower : Real.exp (-z)≤mass) (xp : 0≤x) (cost : mass*x≤y) :
    x≤Real.exp z*y := by
  have h := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right lower xp).trans cost) (Real.exp_pos z).le
  simpa only [←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] using h
end GTAll.ClockMargins
