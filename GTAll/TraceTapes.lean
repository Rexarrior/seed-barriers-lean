import GTAll.OptionalWealth

namespace GTAll.Clocks
open MeasureTheory ProbabilityTheory
set_option autoImplicit false

def RankTape : ℕ → Type
  | 0 => Unit
  | k+1 => Fin (endCount k+1) × RankTape k

def WaitTape : ℕ → Type
  | 0 => Unit
  | k+1 => ℝ × WaitTape k

def rankSpace : (k : ℕ) → MeasurableSpace (RankTape k)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | k+1 => @Prod.instMeasurableSpace _ _ inferInstance (rankSpace k)

def waitingSpace : (k : ℕ) → MeasurableSpace (WaitTape k)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | k+1 => @Prod.instMeasurableSpace _ _ (inferInstanceAs (MeasurableSpace ℝ)) (waitingSpace k)

instance (k : ℕ) : MeasurableSpace (RankTape k) := rankSpace k
instance (k : ℕ) : MeasurableSpace (WaitTape k) := waitingSpace k

noncomputable def rankLaw : (k : ℕ) → Measure (RankTape k)
  | 0 => Measure.dirac ()
  | k+1 => (choiceLaw (endCount k)).prod (rankLaw k)

noncomputable def waitingLaw : (k : ℕ) → Measure (WaitTape k)
  | 0 => Measure.dirac ()
  | k+1 => (gapLaw (endCount k)).prod (waitingLaw k)

instance rank_tape_probability (k : ℕ) : IsProbabilityMeasure (rankLaw k) := by
  induction k with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  | succ k prev => change IsProbabilityMeasure ((choiceLaw _).prod (rankLaw k)); infer_instance

instance waiting_probability (k : ℕ) : IsProbabilityMeasure (waitingLaw k) := by
  induction k with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  | succ k prev => change IsProbabilityMeasure ((gapLaw _).prod (waitingLaw k)); infer_instance

private theorem cross_law {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c] [IsProbabilityMeasure d] :
    MeasurePreserving (fun z : (A × B) × (C × D) => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have bc := ((Measure.measurePreserving_swap (μ:=b) (ν:=c)).prod (MeasurePreserving.id d)).comp
    ((measurePreserving_prodAssoc b c d).symm MeasurableEquiv.prodAssoc)
  have middle := (measurePreserving_prodAssoc c b d).comp bc
  exact ((measurePreserving_prodAssoc a c (b.prod d)).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id a).prod middle).comp (measurePreserving_prodAssoc a b (c.prod d)))

def mergeTapes : (k : ℕ) → RankTape k × WaitTape k → TimeTrace k
  | 0,_ => ()
  | k+1,z => (z.1.1,z.2.1,mergeTapes k (z.1.2,z.2.2))

/-- Every full trace has independent winner ranks and independent waiting
    gaps with their exact decreasing rates, jointly for the whole prefix. -/
theorem merge_law (k : ℕ) :
    MeasurePreserving (mergeTapes k) ((rankLaw k).prod (waitingLaw k)) (traceLaw k) := by
  induction k with
  | zero => exact ⟨measurable_const,by simp [rankLaw,waitingLaw,traceLaw,mergeTapes]⟩
  | succ k ih =>
    let R := choiceLaw (endCount k)
    let W := gapLaw (endCount k)
    exact (measurePreserving_prodAssoc R W (traceLaw k)).comp
      (((MeasurePreserving.id (R.prod W)).prod ih).comp (cross_law R (rankLaw k) W (waitingLaw k)))
end GTAll.Clocks
