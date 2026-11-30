import GTAll.DeadlinePhysicalWordLaw
import GTAll.DeadlineWordHybrid

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- At every fixed duration vector the two scientific families have their prescribed
row marginals on the original physical free edges with independent completion bits. -/
theorem original_physical_row_laws (M : Model V C) (g : Geometry M)
    (pos : ∀ v∈M.slow,0<M.threshold v) (f : ℕ) (order : List (C × V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let n := Fintype.card V
    let I := PhysicalCell V f n
    let D := randomEdges M.slow
    let s := initial order ∅
    let F (x : (↥D ⊕ I) → Bool) := physicalWord M (liftFree D (fun e => x (.inl e))) f n s (fun i => x (.inr i))
    let P := Measure.pi (fun _ : ↥D ⊕ I => μ)
    P.map (fun x => wordColumns M (F x))=Measure.pi (fun c => Measure.pi (fun _ : Fin f × Fin (members M c).card => μ)) ∧
    P.map (fun x => wordMarks (F x))=Measure.pi (fun _ : V => Measure.pi (fun _ : Fin n => μ)) := by
  let n := Fintype.card V
  let I := PhysicalCell V f n
  let D := randomEdges M.slow
  let s := initial order (∅ : Finset C)
  let F (x : (↥D ⊕ I) → Bool) := physicalWord M (liftFree D (fun e => x (.inl e))) f n s (fun i => x (.inr i))
  let P := Measure.pi (fun _ : ↥D ⊕ I => μ)
  have law : P.map F=Measure.pi (fun _ : I => μ) := original_physical_word_law M g pos f order uniq fixed μ
  let marks : (Σ _ : V,Fin n) ↪ I := ⟨fun k => .inr (k.1,k.2),by
    rintro ⟨v,i⟩ ⟨v',i'⟩ eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj eq)
    rfl⟩
  change P.map ((wordColumns M) ∘ F)=_ ∧ P.map (wordMarks ∘ F)=_
  rw [←Measure.map_map (measurable_of_countable _) (measurable_of_countable F),
    ←Measure.map_map (measurable_of_countable wordMarks) (measurable_of_countable F),law]
  exact ⟨injective_grouped_bits _ (componentWordEmbedding M f n) μ,injective_grouped_bits _ marks μ⟩

end GTAll.Service
