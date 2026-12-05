import GTAll.EnumerationInput
import Mathlib.MeasureTheory.Measure.Real

namespace GTAll.Enumeration
open MeasureTheory Finset
set_option autoImplicit false

variable {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]

def avoids (E : I → Set Ω) (T : Finset I) : Set Ω := {w | ∀ j∈T,w∉E j}

omit [DecidableEq I] [MeasurableSpace Ω] in
private theorem avoids_antitone (E : I → Set Ω) {S T : Finset I} (sub : S⊆T) :
    avoids E T ⊆ avoids E S := fun _ h j hj => h j (sub hj)

/-- Conditioning on previously avoided atomic events costs a factor of at most
    two in each bad-event probability when the total neighboring weight is
    at most one quarter. Zero-mass histories are allowed throughout. -/
theorem avoidance_conditional (μ : Measure Ω) [IsProbabilityMeasure μ] (E : I → Set Ω)
    (near : I → Finset I) (p : I → ℝ) (pos : ∀ i,0≤p i)
    (small : ∀ i,∑ j∈near i,p j≤1/4)
    (disjoint_bound : ∀ i T,i∉T → Disjoint T (near i) →
      μ.real (E i ∩ avoids E T)≤p i*μ.real (avoids E T)) :
    ∀ T : Finset I,∀ i∉T,μ.real (E i ∩ avoids E T)≤2*p i*μ.real (avoids E T) := by
  classical
  intro T
  induction T using Finset.strongInductionOn
  rename_i T ih
  intro i hi
  let S := T \ near i
  let N := T ∩ near i
  have sub : S⊆T := sdiff_subset
  have clean : Disjoint S (near i) := Finset.disjoint_left.mpr (fun _ ha => (mem_sdiff.mp ha).2)
  have est := disjoint_bound i S (fun h => hi (sub h)) clean
  by_cases eq : S=T
  · rw [eq] at est
    exact est.trans (by nlinarith only [mul_nonneg (pos i) (measureReal_nonneg (μ:=μ) (s:=avoids E T))])
  have strict : S⊂T := Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩
  have cover : avoids E S ⊆ avoids E T ∪ (⋃ j∈N,E j ∩ avoids E S) := by
    intro w h
    by_cases good : w∈avoids E T
    · exact Or.inl good
    · right
      change ¬∀ j∈T,w∉E j at good
      push_neg at good
      obtain ⟨j,hj,hE⟩ := good
      have nj : j∈near i := by by_contra no; exact h j (mem_sdiff.mpr ⟨hj,no⟩) hE
      exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨mem_inter.mpr ⟨hj,nj⟩,hE,h⟩⟩
  have prob := (measureReal_mono (μ:=μ) cover).trans ((measureReal_union_le _ _).trans
    (add_le_add_left (measureReal_biUnion_finset_le N (fun j => E j ∩ avoids E S)) _))
  have cost (j) (hj : j∈N) := ih S strict j (fun h => (mem_sdiff.mp h).2 (mem_inter.mp hj).2)
  have sum := sum_le_sum cost
  have exact_cost : (∑ j∈N,2*p j*μ.real (avoids E S))=
      2*(∑ j∈N,p j)*μ.real (avoids E S) := by rw [←sum_mul,←mul_sum]
  rw [exact_cost] at sum
  have subcost := (sum_le_sum_of_subset_of_nonneg (show N⊆near i from inter_subset_right) (fun j _ _ => pos j)).trans (small i)
  have half : μ.real (avoids E S)≤2*μ.real (avoids E T) := by
    nlinarith only [prob,sum,mul_le_mul_of_nonneg_right subcost (measureReal_nonneg (μ:=μ) (s:=avoids E S))]
  have monot := measureReal_mono (μ:=μ) (Set.inter_subset_inter_right (E i) (avoids_antitone E sub))
  exact monot.trans (est.trans ((mul_le_mul_of_nonneg_left half (pos i)).trans_eq (by ring)))

/-- An exponential lower bound on avoiding all events, with no asymptotic
    notation. The matching model must discharge the explicit disjoint bound. -/
theorem avoidance_exponential (μ : Measure Ω) [IsProbabilityMeasure μ] (E : I → Set Ω)
    (near : I → Finset I) (p : I → ℝ) (pos : ∀ i,0≤p i) (cap : ∀ i,p i≤1/4)
    (small : ∀ i,∑ j∈near i,p j≤1/4)
    (disjoint_bound : ∀ i T,i∉T → Disjoint T (near i) →
      μ.real (E i ∩ avoids E T)≤p i*μ.real (avoids E T)) (T : Finset I) :
    Real.exp (-4*∑ j∈T,p j)≤μ.real (avoids E T) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [avoids]
  | @insert i T outside ih =>
    have split : avoids E T ⊆ avoids E (insert i T) ∪ E i ∩ avoids E T := by
      intro w h; by_cases hit : w∈E i
      · exact Or.inr ⟨hit,h⟩
      · left; intro j hj; rcases mem_insert.mp hj with rfl|hj; exact hit; exact h j hj
    have mass := (measureReal_mono (μ:=μ) split).trans (measureReal_union_le _ _)
    have bad := avoidance_conditional μ E near p pos small disjoint_bound T i outside
    have step : (1-2*p i)*μ.real (avoids E T)≤μ.real (avoids E (insert i T)) := by linarith only [mass,bad]
    have h : 0<1-2*p i := by linarith [cap i]
    have logB := Real.one_sub_inv_le_log_of_pos h
    have a : (1-2*p i)⁻¹≤1+4*p i := by
      rw [inv_eq_one_div,div_le_iff₀ h]; nlinarith only [mul_nonneg (pos i) (sub_nonneg.mpr (cap i))]
    have b : Real.exp (-4*p i)≤1-2*p i := by rw [←Real.le_log_iff_exp_le h]; linarith
    rw [sum_insert outside,mul_add,Real.exp_add]
    exact (mul_le_mul b ih (Real.exp_pos _).le h.le).trans step

end GTAll.Enumeration
