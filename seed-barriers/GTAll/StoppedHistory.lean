import GTAll.HistoryMixture
import GTAll.PhysicalCap

namespace GTAll.Enumeration
open MeasureTheory Finset
set_option autoImplicit false

/-- A full physical event up to time h agrees with its measurable capped test
    except on overflow, itself determined from the capped path and its next
    waiting innovation. -/
theorem stopped_event_distance {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace H]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    (a : X → H) (b : Y → H) (A : Set X) (B : Set Y) (T O : Set H)
    (ha : A \ (a ⁻¹' O)=(a ⁻¹' T) \ (a ⁻¹' O)) (hb : B \ (b ⁻¹' O)=(b ⁻¹' T) \ (b ⁻¹' O))
    {δ η : ℝ} (comparison : ∀ S : Set H,P.real (a ⁻¹' S)≤Q.real (b ⁻¹' S)+δ ∧ Q.real (b ⁻¹' S)≤P.real (a ⁻¹' S)+δ)
    (over : P.real (a ⁻¹' O)≤η) :
    |P.real A-Q.real B|≤2*δ+η := by
  let U := T \ O
  have eqA : A \ (a ⁻¹' O)=a ⁻¹' U := ha
  have eqB : B \ (b ⁻¹' O)=b ⁻¹' U := hb
  have sa : A⊆(a ⁻¹' U) ∪ (a ⁻¹' O) := by
    intro x hx; by_cases z : a x∈O
    · exact Or.inr z
    · exact Or.inl (eqA ▸ (show x∈A \ (a ⁻¹' O) from ⟨hx,z⟩))
  have sb : B⊆(b ⁻¹' U) ∪ (b ⁻¹' O) := by
    intro x hx; by_cases z : b x∈O
    · exact Or.inr z
    · exact Or.inl (eqB ▸ (show x∈B \ (b ⁻¹' O) from ⟨hx,z⟩))
  have la : P.real (a ⁻¹' U)≤P.real A := measureReal_mono (eqA ▸ Set.diff_subset)
  have lb : Q.real (b ⁻¹' U)≤Q.real B := measureReal_mono (eqB ▸ Set.diff_subset)
  have capA := (measureReal_mono (μ:=P) sa).trans (measureReal_union_le _ _)
  have capB := (measureReal_mono (μ:=Q) sb).trans (measureReal_union_le _ _)
  have dp : 0≤δ := by simpa using (comparison ∅).1
  exact abs_le.mpr ⟨by linarith only [(comparison U).2,(comparison O).2,capB,la,over],
    by linarith only [(comparison U).1,capA,lb,over,dp]⟩

end GTAll.Enumeration
