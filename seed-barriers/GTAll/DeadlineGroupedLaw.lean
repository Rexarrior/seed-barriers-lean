import GTAll.DeadlineFlatWord
import GTAll.DeadlineAddressFibers

namespace GTAll.Service
open Finset MeasureTheory GTAll.Marks
open Classical

/-- Finite groups of separately addressed Bernoulli cells have a product
of row laws, including components with different numbers of ordinary vertices. -/
theorem injective_grouped_bits {I C : Type*} [Fintype I] [Fintype C] (J : C → Type*)
    [∀ c,Fintype (J c)] (addr : (Σ c,J c) ↪ I) (μ : Measure Bool) [IsProbabilityMeasure μ] :
    (Measure.pi (fun _ : I => μ)).map (fun x c (j : J c) => x (addr ⟨c,j⟩))=
      Measure.pi (fun c => Measure.pi (fun _ : J c => μ)) := by
  let Q := Measure.pi (fun _ : (Σ c,J c) => μ)
  let cur (x : (Σ c,J c) → Bool) (c) (j : J c) := x ⟨c,j⟩
  have stage : Q.map cur=Measure.pi (fun c => Measure.pi (fun _ : J c => μ)) := by
    apply Measure.ext_of_singleton
    intro y
    have fib : cur ⁻¹' {y}={fun a : (Σ c,J c) => y a.1 a.2} := by
      ext x
      constructor
      · intro h; funext a; exact congrFun (congrFun (show cur x=y from h) a.1) a.2
      · rintro rfl; rfl
    rw [Measure.map_apply (measurable_of_countable cur) (measurableSet_singleton _),fib]
    rw [←Set.univ_pi_singleton,Measure.pi_pi,←Set.univ_pi_singleton,Measure.pi_pi]
    simp_rw [←Set.univ_pi_singleton (y _),Measure.pi_pi]
    exact Fintype.prod_sigma _
  have law := independent_subset μ addr
  change (Measure.pi _).map (cur ∘ (fun (x : I → Bool) i => x (addr i)))=_
  rw [←Measure.map_map (measurable_of_countable cur) (measurable_of_countable _),law]; exact stage

variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- The scientific U cells have distinct outside-rank/ordinary-label
coordinates across all components. -/
noncomputable def componentWordEmbedding (M : Model V C) (f n : ℕ) :
    (Σ c : C,Fin f × Fin (members M c).card) ↪ PhysicalCell V f n :=
  ⟨fun k => .inl (k.2.1,(members M k.1).orderEmbOfFin rfl k.2.2),by
    rintro ⟨c,i,j⟩ ⟨c',i',j'⟩ h
    obtain ⟨same,label⟩ := Prod.mk.inj (Sum.inl.inj h)
    have left := (mem_filter.mp (orderEmbOfFin_mem (members M c) rfl j)).2
    have right := (mem_filter.mp (orderEmbOfFin_mem (members M c') rfl j')).2
    rw [label] at left
    obtain rfl := Option.some.inj (left.symm.trans right)
    obtain rfl := (members M c).orderEmbOfFin rfl |>.injective label
    cases same; rfl⟩

end GTAll.Service
