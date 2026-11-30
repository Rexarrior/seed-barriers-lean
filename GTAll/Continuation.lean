import GTAll.MarkArray
import Mathlib.Probability.ProductMeasure

namespace GTAll.Marks
open Finset MeasureTheory
variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

abbrev Tape (V : Type*) := (ℕ × V) → Bool

def splice (p : (Cell n V → Bool) × Tape V) (j : ℕ × V) : Bool :=
  if h : j.1 < n then p.1 (⟨j.1,h⟩,j.2) else p.2 j

omit [Fintype V] [DecidableEq V] in
theorem splice_measurable : Measurable (splice (n:=n) (V:=V)) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : j.1 < n
  · simpa [splice,h] using (measurable_pi_apply ((⟨j.1,h⟩ : Fin n),j.2)).comp
      (measurable_fst : Measurable (Prod.fst : (Cell n V → Bool) × Tape V → _))
  · simpa [splice,h] using (measurable_pi_apply j).comp
      (measurable_snd : Measurable (Prod.snd : (Cell n V → Bool) × Tape V → _))

/-- Append an independent infinite tail after a finite iid block. This is a
    single probability measure on the entire time-indexed tape. -/
theorem splice_product (μ : Measure Bool) [IsProbabilityMeasure μ] :
    ((Measure.pi (fun _ : Cell n V => μ)).prod
      (Measure.infinitePi (fun _ : ℕ × V => μ))).map splice =
      Measure.infinitePi (fun _ : ℕ × V => μ) := by
  classical
  apply Measure.eq_infinitePi
  intro s B hB
  let embed (i : Cell n V) : ℕ × V := (i.1.val,i.2)
  let a := univ.filter (fun i : Cell n V => embed i ∈ s)
  let z := s.filter (fun j => ¬j.1 < n)
  have fiber : splice ⁻¹' Set.pi (s : Set (ℕ × V)) B =
      (Set.pi (a : Set (Cell n V)) (fun i => B (embed i))) ×ˢ (Set.pi (z : Set (ℕ × V)) B) := by
    ext x
    change (∀ j ∈ s, splice x j ∈ B j) ↔
      (∀ i ∈ a, x.1 i ∈ B (embed i)) ∧ (∀ j ∈ z, x.2 j ∈ B j)
    constructor
    · intro h
      constructor
      · intro i hi
        have hh := h (embed i) (mem_filter.mp hi).2
        simpa [embed,splice,i.1.isLt] using hh
      · intro j hj
        obtain ⟨hj,hz⟩ := mem_filter.mp hj
        simpa [splice,hz] using h j hj
    · rintro ⟨ha,ht⟩ j hj
      by_cases h : j.1 < n
      · simpa [splice,h,embed] using ha (⟨j.1,h⟩,j.2)
          (mem_filter.mpr ⟨mem_univ _,hj⟩)
      · simpa [splice,h] using ht j (mem_filter.mpr ⟨hj,h⟩)
  rw [Measure.map_apply splice_measurable (MeasurableSet.pi s.countable_toSet hB),
    fiber,Measure.prod_prod, ← Measure.infinitePi_eq_pi,
    Measure.infinitePi_pi _ (fun _ hi => hB _ (mem_filter.mp hi).2),
    Measure.infinitePi_pi _ (fun _ hi => hB _ (mem_filter.mp hi).1)]
  have low : ∏ i ∈ a, μ (B (embed i)) = ∏ j ∈ s.filter (fun j => j.1 < n), μ (B j) := by
    apply prod_bij (fun i _ => embed i)
    · intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).2,i.1.isLt⟩
    · intro i _ j _ h
      apply Prod.ext (Fin.ext (congrArg (Prod.fst : ℕ × V → ℕ) h)) (congrArg (Prod.snd : ℕ × V → V) h)
    · intro j hj
      obtain ⟨hs,hn⟩ := mem_filter.mp hj
      exact ⟨(⟨j.1,hn⟩,j.2),mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩
    · intro i _
      rfl
  rw [low]
  exact prod_filter_mul_prod_filter_not s _ _

/-- Given seeds and labels, the original-graph construction and independent
    tail together generate a countably infinite iid array, even past extinction. -/
theorem extended_product (S : Finset V) (R : V → ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ] :
    ((Measure.pi (fun _ : Address n V => μ)).prod
      (Measure.infinitePi (fun _ : ℕ × V => μ))).map
      (fun w => splice (latent S R w.1,w.2)) =
      Measure.infinitePi (fun _ : ℕ × V => μ) := by
  have h : MeasurePreserving (latent S R) (Measure.pi (fun _ : Address n V => μ))
      (Measure.pi (fun _ : Cell n V => μ)) := ⟨measurable_of_countable _,latent_product S R μ⟩
  have ht := h.prod (MeasurePreserving.id (Measure.infinitePi (fun _ : ℕ × V => μ)))
  have hs : MeasurePreserving (splice (n:=n) (V:=V)) _ _ :=
    ⟨splice_measurable,splice_product μ⟩
  exact (hs.comp ht).map_eq

end GTAll.Marks
