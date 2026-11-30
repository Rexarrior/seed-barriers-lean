import GTAll.PrescribedFiniteReflection
import GTAll.PathMesh
namespace GTAll.Prescribed
open Finset Set Filter Topology MeasureTheory ProbabilityTheory GTAll.Path

/-- A one-sided maximal bound on the actual continuum. Continuity need
hold only almost surely. All independence and normality assumptions
concern finitely many coordinates at deterministic times. -/
theorem continuous_reflection_upper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t)) {T : ℝ} (tp : 0≤T)
    (ct : ∀ᵐ ω ∂P,ContinuousOn (fun t => B t ω) (Icc 0 T))
    (gauss : ∀ t∈Icc 0 T,P.map (fun ω => B T ω-B t ω)=gaussianReal 0 (T-t).toNNReal)
    (future : ∀ t∈Icc 0 T,∀ (I : Type) [Fintype I] (s : I → ℝ), (∀ i,s i∈Icc 0 t) →
      IndepFun (fun ω i => B (s i) ω) (fun ω => B T ω-B t ω) P) (a : ℝ) :
    P.real {ω | ∃ t∈Icc 0 T,a<B t ω}≤2*P.real {ω | a<B T ω} := by
  classical
  let grid (n : ℕ) := ((range (n+1)) ×ˢ (range (n+1))).image (fun q : ℕ×ℕ => (mesh tp q.1 q.2).val)
  have times n {t : ℝ} (h : t∈grid n) : t∈Icc 0 T := by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact (mesh tp q.1 q.2).property
  let E (n : ℕ) := {ω | ∃ t : ↥(grid n),a<B t.val ω}
  have mono : Monotone E := by
    intro n m nm ω h
    obtain ⟨t,cross⟩ := h
    have inc : grid n ⊆ grid m := by
      apply image_subset_image
      exact product_subset_product (range_mono (by omega)) (range_mono (by omega))
    exact ⟨⟨t.val,inc t.property⟩,cross⟩
  have price (n) : P.real (E n)≤2*P.real {ω | a<B T ω} := by
    apply finite_reflection_upper P (fun i : ↥(grid n) => B i.val) (B T) (fun i => bm _) (bm T) a
    · intro i
      apply future i.val (times n i.property)
      intro j
      exact ⟨(times n j.val.property).1,j.property⟩
    · intro i
      have median := centered_gaussian_nonnegative_half (T-i.val).toNNReal
      rw [←gauss i.val (times n i.property),map_measureReal_apply ((bm T).sub (bm i.val)) measurableSet_Ici] at median
      exact median
  have eq : {ω | ∃ t∈Icc 0 T,a<B t ω}=ᵐ[P] ⋃ n,E n := by
    filter_upwards [ct] with ω path
    apply propext
    constructor
    · rintro ⟨t,ht,yes⟩
      obtain ⟨k,_,lim⟩ := mesh_approx tp (⟨t,ht⟩ : Time 0 T)
      have conv : Tendsto (fun n => B (mesh tp n (k n)).val ω) atTop (𝓝 (B t ω)) :=
        (continuousOn_iff_continuous_restrict.mp path).continuousAt.tendsto.comp (lim.mono_right nhdsWithin_le_nhds)
      obtain ⟨n,hn⟩ := (conv.eventually (lt_mem_nhds yes)).exists
      refine mem_iUnion.mpr ⟨max n (k n),⟨(mesh tp n (k n)).val,?_⟩,hn⟩
      exact mem_image.mpr ⟨(n,k n),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,rfl⟩
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      obtain ⟨t,cross⟩ := hn
      exact ⟨t.val,times n t.property,cross⟩
  rw [measureReal_congr eq]
  have conv := (ENNReal.tendsto_toReal (measure_ne_top P (⋃ n,E n))).comp (tendsto_measure_iUnion_atTop (μ:=P) mono)
  exact le_of_tendsto' conv price
end GTAll.Prescribed
