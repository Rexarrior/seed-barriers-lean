import GTAll.QueueOriginalIntegral
import GTAll.ReferenceEnvironmentData
namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks
open Classical

/-- A shared graph is disintegrated only after evaluating a statistic of all
its private-seed trials. This covers the square of a seed expectation. -/
theorem original_shared_graph_free_cube_integral {V : Type*} [Fintype V] [LinearOrder V]
    (N : ℕ) (r : V → ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ]
    (F : SimpleGraph (Ordinary r) → (↥(randomEdges (univ.filter (fun v => 2≤r v))) → Bool) → ℝ) :
    let D := randomEdges (univ.filter (fun v => 2≤r v))
    let P := Measure.pi (fun _ : Address N V => μ)
    let Q := Measure.pi (fun _ : ↥D => μ)
    let G (z : Address N V → Bool) := (graph z).induce {i | r i=1}
    (∫ z,F (G z) (fun i : ↥D => z (.inl i.val)) ∂P)=∫ z,∫ b,F (G z) b ∂Q ∂P := by
  intro D P Q G
  let η := Measure.dirac ()
  letI : IsProbabilityMeasure η := by dsimp only [η]; infer_instance
  have one := original_graph_integral_by_environment N r μ η (fun H b _ => F H b)
  have two := original_graph_integral_by_environment N r μ η (fun H _ _ => ∫ b,F H b ∂Q)
  dsimp only at one two
  rw [integral_prod _ Integrable.of_finite] at one two
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at one two
  exact one.trans two.symm

/-- Original thresholds and original undirected graph, with a bounded
clock-integrated statistic allowed to depend on every threshold. -/
theorem original_joint_shared_graph_integral {n : ℕ} (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (μ : Measure Bool) [IsProbabilityMeasure μ] (K : ℝ)
    (F : ∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → (↥(randomEdges (univ.filter (fun v => 2≤r v))) → Bool) → ℝ)
    (bound : ∀ r H b,‖F r H b‖≤K) :
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    let H (z : ReferenceInput n) := (graph z.2).induce {i | z.1 i=1}
    let D (r : Fin n → ℕ) := randomEdges (univ.filter (fun j => 2≤r j))
    (∫ z,F z.1 (H z) (fun i : ↥(D z.1) => z.2 (.inl i.val)) ∂P)=
      ∫ z,∫ b,F z.1 (H z) b ∂Measure.pi (fun _ : ↥(D z.1) => μ) ∂P := by
  intro P H D
  let X (z : ReferenceInput n) := F z.1 (H z) (fun i : ↥(D z.1) => z.2 (.inl i.val))
  let Y (z : ReferenceInput n) := ∫ b,F z.1 (H z) b ∂Measure.pi (fun _ : ↥(D z.1) => μ)
  have bd (z) : ‖Y z‖≤K := (norm_integral_le_integral_norm _).trans
    ((integral_mono Integrable.of_finite (integrable_const K) (fun b => bound _ _ b)).trans_eq (by simp))
  have int (f : ReferenceInput n → ℝ) (b : ∀ z,‖f z‖≤K) : Integrable f P :=
    (integrable_const K).mono' (measurable_of_countable _).aestronglyMeasurable (.of_forall b)
  have iX := int X (fun _ => bound _ _ _)
  have iY := int Y bd
  change (∫ z,X z ∂P)=∫ z,Y z ∂P
  dsimp only [P] at iX iY ⊢
  rw [integral_prod _ iX,integral_prod _ iY]
  exact integral_congr_ae (.of_forall (fun r => original_shared_graph_free_cube_integral n r μ (F r)))
end GTAll.Service
