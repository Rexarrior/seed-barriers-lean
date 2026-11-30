import GTAll.QueueOriginalSeedMixture

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Clocks
open Classical
variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I]
local instance originalQueueResamplingSpace : MeasurableSpace (Finset V) := ⊤
local instance originalQueueResamplingDiscrete : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

/-- The integral with the *same* graph used to determine the environment and
to drive the queue equals the integral of its frozen estimates on the original
graph law. The seed budget, the statistic and an environment mask may all use
the entire revealed induced graph. -/
theorem original_graph_frozen_expectation (N : ℕ) (r : V → ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ]
    (k : SimpleGraph (Ordinary r) → ℕ) (kn : ∀ H,k H≤Fintype.card V)
    (F : SimpleGraph (Ordinary r) → Finset V →
      ((↥(randomEdges (univ.filter (fun v => 2≤r v))) ⊕ I) → Bool) → ℝ) :
    let D := randomEdges (univ.filter (fun v => 2≤r v))
    let P := Measure.pi (fun _ : Address N V => μ)
    let J := Measure.pi (fun _ : I => μ)
    let Q := Measure.pi (fun _ : ↥D ⊕ I => μ)
    let G (x : Address N V → Bool) := (graph x).induce {v | r v=1}
    (∫ z,(∫ S,F (G z.1) S (Sum.elim (fun e : ↥D => z.1 (.inl e.val)) z.2)
      ∂seeds (k (G z.1)) (kn (G z.1))) ∂P.prod J)=
      ∫ x,(∫ z,F (G x) z.1 z.2 ∂(seeds (k (G x)) (kn _)).prod Q) ∂P := by
  let D := randomEdges (univ.filter (fun v => 2≤r v))
  let P := Measure.pi (fun _ : Address N V => μ)
  let J := Measure.pi (fun _ : I => μ)
  let Q := Measure.pi (fun _ : ↥D ⊕ I => μ)
  let G (x : Address N V → Bool) := (graph x).induce {v | r v=1}
  let φ (H : SimpleGraph (Ordinary r)) := ∫ z,F H z.1 z.2 ∂(seeds (k H) (kn H)).prod Q
  have eq := original_graph_seed_word_integral N r μ k kn F
  have other := original_graph_integral_by_environment N r μ J (fun H _ _ => φ H)
  dsimp only at other
  rw [integral_prod _ Integrable.of_finite] at other
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at other
  exact eq.trans other.symm

end GTAll.Service
