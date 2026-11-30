import GTAll.QuenchedPrintedTapeData
import GTAll.QuenchedUnrestrictedReferenceScalar
import GTAll.QuenchedClockSeedTailFubini
namespace GTAll.Service
open Finset Set MeasureTheory GTAll.Quenched GTAll.Clocks GTAll.Marks GTAll.Revealment GTAll.ERCenter
open Classical
open scoped symmDiff
attribute [local instance 2000] wordProbabilityEq
attribute [local instance] errorSeedSpace errorSeedDiscrete
set_option maxHeartbeats 1400000

/-- The probability of a terminal/reference disagreement is Borel as a
function of the continuous shared clock vector, on every observed graph. -/
theorem terminal_reference_disagreement_clock_measurable {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (k : Fin (n+1)) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f h : ℕ) (p a cut : ℝ) (p1 : p≤1)
    (target : ℕ) :
    Measurable (fun ω : Fin n → ℝ => fullTapeTerminalDisagreement r H k (fun _ => ω) ord scan walk f h p p1 a cut target) := by
  let D := randomEdges (univ.filter (fun v => 2≤r v))
  let J := PhysicalCell (Fin n) f (Fintype.card (Fin n))
  let P := Measure.pi (fun _ : ↥D ⊕ J => coin p p1)
  let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
  letI : IsProbabilityMeasure σ := by dsimp only [σ]; infer_instance
  let T (S : Finset (Fin n)) (b : Bits (↥D⊕J)) := target≤(closure (graphFromObservation r H (fun i => b (.inl i))) r S).card
  let X (S : Finset (Fin n)) (b : Bits (↥D⊕J)) := unrestrictedReferenceScalar r H S ord scan walk f h p a b
  let A S b (ω : Fin n → ℝ) := (T S b ∧ ¬ -cut<X S b ω) ∨ (-cut<X S b ω ∧ ¬T S b)
  have am S b : MeasurableSet {ω | A S b ω} := by
    have good : MeasurableSet {ω | -cut<X S b ω} := measurableSet_lt measurable_const (unrestricted_reference_scalar_clock_measurable ..)
    by_cases ht : T S b
    · simpa only [A,ht,true_and,not_true_eq_false,and_false,or_false] using good.compl
    · simpa only [A,ht,false_and,not_false_eq_true,and_true,false_or] using good
  have result := (clock_seed_tape_event_fubini σ P (clockProduct n) A am).1
  simp_rw [terminal_disagreement_uses_unrestricted_scalar]
  exact result

theorem reference_test_clock_measurable {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (k : Fin (n+1)) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f h : ℕ) (p a : ℝ) (p1 : p≤1)
    (A : Set ℝ) (ma : MeasurableSet A) :
    Measurable (fun ω : Fin n → ℝ => fullTapeReferenceEvent r H k (fun _ => ω) ord scan walk f h p p1 a A) := by
  let D := randomEdges (univ.filter (fun v => 2≤r v))
  let J := PhysicalCell (Fin n) f (Fintype.card (Fin n))
  let P := Measure.pi (fun _ : ↥D ⊕ J => coin p p1)
  let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
  letI : IsProbabilityMeasure σ := by dsimp only [σ]; infer_instance
  let event S b (ω : Fin n → ℝ) := unrestrictedReferenceScalar r H S ord scan walk f h p a b ω∈A
  have result := (clock_seed_tape_event_fubini σ P (clockProduct n) event
    (fun S b => unrestricted_reference_scalar_clock_measurable r H S ord scan walk f h p a b ma)).1
  simp_rw [unrestricted_scalar_has_reference_test]
  exact result
end GTAll.Service
