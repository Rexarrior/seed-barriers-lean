import GTAll.PrescribedJointTerminalReflection
namespace GTAll.Prescribed
open Finset Set Filter Topology MeasureTheory ProbabilityTheory GTAll.Path

/-- Reflection with a terminal constraint on the full compact interval.
A simultaneous excursion above a and terminal observation below b costs
at most the tail beyond 2a-b, with no factor two. -/
theorem continuous_joint_terminal_reflection {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t)) {T : ℝ} (tp : 0≤T)
    (ct : ∀ᵐ ω ∂P,ContinuousOn (fun t => B t ω) (Icc 0 T))
    (gauss : ∀ t∈Icc 0 T,P.map (fun ω => B T ω-B t ω)=gaussianReal 0 (T-t).toNNReal)
    (future : ∀ t∈Icc 0 T,∀ (I : Type) [Fintype I] (s : I → ℝ), (∀ i,s i∈Icc 0 t) →
      IndepFun (fun ω i => B (s i) ω) (fun ω => B T ω-B t ω) P) (a b : ℝ) :
    P.real ({ω | ∃ t∈Icc 0 T,a<B t ω}∩{ω | B T ω<b})≤P.real {ω | 2*a-b<B T ω} := by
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

  let L : Set Ω := {ω | B T ω<b}
  let D (t : ℝ) (ω : Ω) := B T ω-B t ω
  have price (n) : P.real (E n∩L)≤P.real {ω | 2*a-b<B T ω} := by
    apply finite_joint_terminal_reflection P (fun i : ↥(grid n) => B i.val) (B T) (fun i => bm _) (bm T) a b
    · intro i
      apply future i.val (times n i.property)
      intro j
      exact ⟨(times n j.val.property).1,j.property⟩
    · intro i
      have dm : Measurable (D i.val) := (bm _).sub (bm _)
      have law := gauss i.val (times n i.property)
      have reflected := negative_centered_gaussian P (D i.val) dm _ law
      have id : (fun ω => -D i.val ω) ⁻¹' Ioi (a-b)=(D i.val) ⁻¹' Iio (b-a) := by
        ext ω
        change a-b < -D i.val ω ↔ D i.val ω < b-a
        constructor <;> intro h <;> linarith only [h]
      change P.real (D i.val ⁻¹' Iio (b-a))=P.real (D i.val ⁻¹' Ioi (a-b))
      rw [←id,←map_measureReal_apply dm.neg measurableSet_Ioi,←map_measureReal_apply dm measurableSet_Ioi,reflected,law]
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

  have joined : (fun ω => ω∈(({y | ∃ t∈Icc 0 T,a<B t y} : Set Ω)∩L))=ᵐ[P] (fun ω => ω∈⋃ n,E n∩L) := by
    filter_upwards [eq] with ω h
    apply propext
    change (_ ∧ _) ↔ _
    rw [show (ω∈{z | ∃ t∈Icc 0 T,a<B t z})=(ω∈⋃ n,E n) from h]
    simp only [mem_iUnion,Set.mem_inter_iff,exists_and_right]
  refine (measureReal_congr joined).trans_le ?_
  have inc : Monotone (fun n => E n∩L) := fun _ _ le => Set.inter_subset_inter (mono le) Subset.rfl
  have conv := (ENNReal.tendsto_toReal (measure_ne_top P (⋃ n,E n∩L))).comp (tendsto_measure_iUnion_atTop (μ:=P) inc)
  exact le_of_tendsto' conv price
end GTAll.Prescribed
