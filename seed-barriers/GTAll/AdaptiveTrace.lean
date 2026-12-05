import GTAll.RaceOutput

namespace GTAll.Clocks

open MeasureTheory ProbabilityTheory

def endCount : ℕ → ℕ
  | 0 => 0
  | k+1 => endCount k+2

theorem endCount_eq (k : ℕ) : endCount k=2*k := by induction k <;> simp [endCount, *, Nat.mul_succ]

/-- A reservation tree is permitted to inspect the whole previous sequence
    of winning labels. It reserves one of the locally remaining ends. -/
def ReservationTree : ℕ → Type
  | 0 => Unit
  | k+1 => Fin (endCount k+2) × (Fin (endCount k+1) → ReservationTree k)

def TimeTrace : ℕ → Type
  | 0 => Unit
  | k+1 => Fin (endCount k+1) × (ℝ × TimeTrace k)

def traceSpace : (k : ℕ) → MeasurableSpace (TimeTrace k)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | k+1 => @Prod.instMeasurableSpace _ _ inferInstance (@Prod.instMeasurableSpace _ _ (inferInstanceAs (MeasurableSpace ℝ)) (traceSpace k))

instance (k : ℕ) : MeasurableSpace (TimeTrace k) := traceSpace k

noncomputable def traceLaw : (k : ℕ) → Measure (TimeTrace k)
  | 0 => Measure.dirac ()
  | k+1 => (choiceLaw (endCount k)).prod ((gapLaw (endCount k)).prod (traceLaw k))

noncomputable def runTree : (k : ℕ) → ReservationTree k → (Fin (endCount k) → ℝ) → TimeTrace k
  | 0,_,_ => ()
  | k+1,tree,w =>
    let step := winnerOutput tree.1 w
    (step.1,(step.2.1,runTree k (tree.2 step.1) step.2.2))

/-- The entire temporal transcript, including every winner and waiting gap,
    has product law under arbitrary rank-adaptive reservations. This is equality
    of measures on the full trace, for all measurable joint history events. -/
theorem adaptive_trace_law (k : ℕ) (tree : ReservationTree k) :
    MeasurePreserving (runTree k tree) (clockProduct (endCount k)) (traceLaw k) := by
  induction k with
  | zero =>
    refine ⟨measurable_const,?_⟩
    change (clockProduct 0).map (fun _ => ())=Measure.dirac ()
    simp
  | succ k ih =>
    let m := endCount k
    let r : Fin (m+2) := tree.1
    let more := fun (j : Fin (m+1)) (p : ℝ × (Fin m → ℝ)) => (p.1,runTree k (tree.2 j) p.2)
    have sectionLaw (j : Fin (m+1)) : MeasurePreserving (more j)
        ((gapLaw m).prod (clockProduct m)) ((gapLaw m).prod (traceLaw k)) :=
      (MeasurePreserving.id (gapLaw m)).prod (ih (tree.2 j))
    have jointly : Measurable (Function.uncurry more) := by
      have sw : Measurable (fun p : (ℝ × (Fin m → ℝ)) × Fin (m+1) => more p.2 p.1) :=
        measurable_from_prod_countable (fun j => (sectionLaw j).measurable)
      exact sw.comp measurable_swap
    have recLaw := (MeasurePreserving.id (choiceLaw m)).skew_product jointly
      (Filter.Eventually.of_forall (fun j => (sectionLaw j).map_eq))
    exact recLaw.comp (adaptive_step r)

end GTAll.Clocks
