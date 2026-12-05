import GTAll.ReferenceWordProbability
import GTAll.ClockMixture
import Mathlib.MeasureTheory.Measure.GiryMonad

namespace GTAll.Service
open MeasureTheory Finset GTAll.Revealment
open Classical
local instance (priority := 2000) clockLawFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- Marginalize the actual conditional word law over a private delay vector,
at fixed labels, induced graph and exact seed set. The equality is finite
and pointwise in the observed environment, also for the original
exponential product clock law. -/
theorem physical_reference_integrate_clocks {n : ℕ} (r : Fin n → ℕ)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent] (S : Finset (Fin n))
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (f h : ℕ) (room : h≤f) {p : ℝ} (hp : 0<p) (p1 : p<1) (α : ℝ)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] :
    μ.bind (fun E => (wordReferenceLaw r H S E ord scan walk f h p p1.le α : Measure ℝ))=
      (wordReferenceLaw r H S (fun _ => 0) ord scan walk f h p p1.le α : Measure ℝ) := by
  have equal (E : Fin n → ℝ) :
      (wordReferenceLaw r H S E ord scan walk f h p p1.le α : Measure ℝ)=
        (wordReferenceLaw r H S (fun _ => 0) ord scan walk f h p p1.le α : Measure ℝ) :=
    (word_reference_canonical r H S E ord scan walk f h room hp p1 α).trans
      (word_reference_canonical r H S (fun _ => 0) ord scan walk f h room hp p1 α).symm
  rw [show (fun E => (wordReferenceLaw r H S E ord scan walk f h p p1.le α : Measure ℝ))=
    (fun _ : Fin n → ℝ => (wordReferenceLaw r H S (fun _ => 0) ord scan walk f h p p1.le α : Measure ℝ)) from funext equal,
    Measure.bind_const,measure_univ,one_smul]

end GTAll.Service
