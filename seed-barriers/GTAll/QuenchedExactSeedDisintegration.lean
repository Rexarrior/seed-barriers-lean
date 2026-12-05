import GTAll.QueueFullGraphResampling
import GTAll.QuenchedExactPrivateSeeds

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Clocks
open Classical
local instance exactMixSeedMeas {n k : ℕ} : MeasurableSpace (ExactSeeds n k) := ⊤
local instance exactMixSeedDisc {n k : ℕ} : DiscreteMeasurableSpace (ExactSeeds n k) := ⟨fun _ => trivial⟩
local instance exactMixFinsetMeas {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance exactMixFinsetDisc {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
local instance (priority := 2000) exactMixFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 1000000

theorem exact_seed_extension_integral {n k : ℕ} (hk : k≤n) (f : ExactSeeds n k → ℝ) :
    (∫ s, (if h : s∈seedOptions (V:=Fin n) k then f ⟨s,h⟩ else 0)
      ∂seeds k (by simpa using hk))=∫ s,f s ∂fixedSeedLaw hk := by
  let g (s : Finset (Fin n)) : ℝ := if h : s∈seedOptions (V:=Fin n) k then f ⟨s,h⟩ else 0
  change (∫ s,g s ∂seeds k _)=_
  rw [←actual_private_seed_measure hk,integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable g).aestronglyMeasurable]
  apply integral_congr_ae
  exact .of_forall (fun s => by simp only [g,dif_pos s.property])

/-- The graph used for the observation on the left is the same graph whose
edges drive the queue. The right hand side freezes the observation and
resamples only the unrevealed coordinates. Exact seeds may have an arbitrary
budget selected by the observed graph. Numerical clocks can be integrated
inside the real statistic before invoking this identity. -/
theorem original_exact_seed_graph_expectation {n : ℕ} {I : Type*} [Fintype I]
    (r : Fin n → ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ]
    (k : SimpleGraph (Ordinary r) → ℕ) (hk : ∀ H,k H≤n)
    (F : ∀ H : SimpleGraph (Ordinary r),ExactSeeds n (k H) →
      ((↥(randomEdges (univ.filter (fun v => 2≤r v))) ⊕ I) → Bool) → ℝ) :
    let D := randomEdges (univ.filter (fun v => 2≤r v))
    let G (x : Address n (Fin n) → Bool) := (graph x).induce {v | r v=1}
    let P := Measure.pi (fun _ : Address n (Fin n) => μ)
    let J := Measure.pi (fun _ : I => μ)
    let Q := Measure.pi (fun _ : ↥D ⊕ I => μ)
    (∫ z,(∫ S,F (G z.1) S (Sum.elim (fun e : ↥D => z.1 (.inl e.val)) z.2)
      ∂fixedSeedLaw (hk (G z.1))) ∂P.prod J)=
      ∫ x,(∫ S,∫ y,F (G x) S y ∂Q ∂fixedSeedLaw (hk (G x))) ∂P := by
  intro D G P J Q
  let extF (H : SimpleGraph (Ordinary r)) (s : Finset (Fin n)) (y : (↥D ⊕ I) → Bool) :=
    if h : s∈seedOptions (V:=Fin n) (k H) then F H ⟨s,h⟩ y else 0
  have raw := original_graph_frozen_expectation n r μ k (fun H => by simpa using hk H) extF
  apply Eq.trans ?_ (Eq.trans raw ?_)
  · apply integral_congr_ae
    exact .of_forall (fun z => (exact_seed_extension_integral (hk (G z.1))
        (fun S => F (G z.1) S (Sum.elim (fun e : ↥D => z.1 (.inl e.val)) z.2))).symm)
  · apply integral_congr_ae
    refine .of_forall (fun x => ?_)
    change (∫ z : Finset (Fin n) × ((↥D ⊕ I) → Bool),extF (G x) z.1 z.2 ∂(seeds (k (G x)) _).prod Q)=_
    rw [integral_prod _ Integrable.of_finite]
    refine Eq.trans ?_ (exact_seed_extension_integral (hk (G x)) (fun S => ∫ y,F (G x) S y ∂Q))
    apply integral_congr_ae
    refine .of_forall (fun s => ?_)
    by_cases h : s∈seedOptions (V:=Fin n) (k (G x))
    · simp only [extF,dif_pos h]
    · simp [extF,h]
end GTAll.Service
