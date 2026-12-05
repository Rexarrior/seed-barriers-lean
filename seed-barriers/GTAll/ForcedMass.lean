import GTAll.ForceTwo
import GTAll.AvoidanceBound
import Mathlib.Probability.Distributions.Uniform

namespace GTAll.Enumeration
open Finset MeasureTheory
set_option autoImplicit false
open scoped Classical

/-- A uniform forcing bijection with m preimages gives the disjoint-event
    probability bound by injection. Keeping a good conditioned path implies
    its original path was good. -/
theorem forcing_count {Ω A : Type*} [Fintype Ω] [Fintype A] (B G : Set Ω)
    (e : Ω ≃ B × A) (keep : ∀ w,(e w).1.val∈G → w∈G) :
    Fintype.card (B ∩ G : Set Ω)*Fintype.card A≤Fintype.card G := by
  let inj : (B ∩ G : Set Ω) × A → G := fun t =>
    let b : B := ⟨t.1.val,t.1.property.1⟩
    let w := e.symm (b,t.2)
    ⟨w,keep w (by simpa [w,b] using t.1.property.2)⟩
  have hi : Function.Injective inj := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    have eq := congrArg (fun t : G => e t.val) h
    simpa [inj,Subtype.ext_iff] using eq
  simpa using Fintype.card_le_of_injective inj hi

theorem forcing_probability {Ω A : Type*} [Fintype Ω] [Nonempty Ω] [Fintype A] [Nonempty A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (B G : Set Ω)
    (e : Ω ≃ B × A) (keep : ∀ w,(e w).1.val∈G → w∈G) :
    let μ := (PMF.uniformOfFintype Ω).toMeasure
    μ.real (B ∩ G)≤(1/(Fintype.card A:ℝ))*μ.real G := by
  classical
  have calcU (S : Set Ω) : (PMF.uniformOfFintype Ω).toMeasure.real S=(Fintype.card S:ℝ)/Fintype.card Ω := by
    rw [measureReal_def,PMF.toMeasure_uniformOfFintype_apply S MeasurableSet.of_discrete,ENNReal.toReal_div]; simp
  dsimp only; rw [calcU,calcU]
  have a : 0<(Fintype.card A:ℝ) := by positivity
  have o : 0<(Fintype.card Ω:ℝ) := by positivity
  have h : (Fintype.card (B ∩ G : Set Ω):ℝ)*Fintype.card A≤Fintype.card G := by exact_mod_cast forcing_count B G e keep
  apply (div_le_iff₀ o).mpr
  calc
    _ = (Fintype.card (B ∩ G : Set Ω):ℝ) := by
      congr 1; exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)
    _ ≤ (Fintype.card G:ℝ)/Fintype.card A := (le_div_iff₀ a).mpr h
    _ = _ := by field_simp; ring

end GTAll.Enumeration
