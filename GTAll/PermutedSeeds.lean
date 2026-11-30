import GTAll.SeedMixtureBound
import Mathlib.Logic.Equiv.Set

namespace GTAll.SeedCoupling
open Finset MeasureTheory GTAll.Clocks

set_option autoImplicit false
open scoped Classical ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Extend a bijection between two finite equal-sized sets to a permutation of their common universe. -/
theorem carries_set (A B : Finset V) (size : A.card=B.card) : ∃ π : Equiv.Perm V,A.map π.toEmbedding=B := by
  classical
  let e : (A:Set V) ≃ (B:Set V) := (Fintype.card_eq.mp (by simpa using size)).some
  let c : ((A:Set V)ᶜ:Set V) ≃ ((B:Set V)ᶜ:Set V) :=
    (Fintype.card_eq.mp (by
      change Fintype.card {x : V // ¬x∈A}=Fintype.card {x : V // ¬x∈B}
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl]
      simpa using congrArg (fun k => Fintype.card V-k) size)).some
  let ext := (Equiv.Set.compl e).symm c
  have sub : A.map ext.val.toEmbedding ⊆ B := by
    intro y hy; obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    have h := ext.property ⟨x,hx⟩
    change ext.val x∈B
    change ext.val x=(e ⟨x,hx⟩).val at h
    rw [h]; exact (e ⟨x,hx⟩).property
  exact ⟨ext.val,eq_of_subset_of_card_le sub (by simpa using size.ge)⟩

noncomputable def imageSet (A : Finset V) (π : Equiv.Perm V) := A.map π.toEmbedding

theorem image_fibres (A B C : Finset V) (bc : B.card=C.card) :
    (univ.filter (fun π : Equiv.Perm V => imageSet A π=B)).card=
      (univ.filter (fun π : Equiv.Perm V => imageSet A π=C)).card := by
  classical
  obtain ⟨q,hq⟩ := carries_set B C bc
  have left (π : Equiv.Perm V) : imageSet A (π.trans q)=(imageSet A π).map q.toEmbedding := by
    simp only [imageSet,map_map,Equiv.trans_toEmbedding]
  have right (π : Equiv.Perm V) : imageSet A (π.trans q.symm)=(imageSet A π).map q.symm.toEmbedding := by
    simp only [imageSet,map_map,Equiv.trans_toEmbedding]
  have back : C.map q.symm.toEmbedding=B := by rw [←hq,map_map]; simp [←Equiv.trans_toEmbedding]
  refine card_bij' (fun π _ => π.trans q) (fun π _ => π.trans q.symm) ?_ ?_ ?_ ?_
  · intro π h; exact mem_filter.mpr ⟨mem_univ _,by rw [left,(mem_filter.mp h).2,hq]⟩
  · intro π h; exact mem_filter.mpr ⟨mem_univ _,by rw [right,(mem_filter.mp h).2,back]⟩
  · intros; ext; simp
  · intros; ext; simp

variable [MeasurableSpace (Equiv.Perm V)] [DiscreteMeasurableSpace (Equiv.Perm V)]
variable [MeasurableSpace (Finset V)] [DiscreteMeasurableSpace (Finset V)]

/-- The full image of a fixed set under a uniform permutation has exactly the
    existing seed measure, including cardinalities zero and the full population. -/
theorem uniform_image (A : Finset V) :
    (PMF.uniformOfFintype (Equiv.Perm V)).toMeasure.map (imageSet A)=seeds A.card (card_le_univ A) := by
  classical
  let U := (PMF.uniformOfFintype (Equiv.Perm V)).toMeasure
  let M := U.map (imageSet A)
  haveI : IsProbabilityMeasure M := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  let opts := seedOptions (V:=V) A.card
  have mem (S : Finset V) : S∈opts ↔ S.card=A.card := by simp [opts,seedOptions]
  have val (S : Finset V) : M {S}=(univ.filter (fun π => imageSet A π=S)).card/(Fintype.card (Equiv.Perm V):ℝ≥0∞) := by
    rw [show M {S}=U ((imageSet A) ⁻¹' {S}) from Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    dsimp only [U]
    rw [PMF.toMeasure_uniformOfFintype_apply _ MeasurableSet.of_discrete]
    simp [Fintype.card_subtype]
  have source : M.real opts=1 := by
    rw [measureReal_def,show M (opts:Set _) = U ((imageSet A) ⁻¹' (opts:Set _)) from Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    have pre : (imageSet A) ⁻¹' (opts:Set _)=Set.univ := by ext π; simp [imageSet,opts,seedOptions]
    simp [pre,U]
  have equal (S) (hS : S∈opts) : M.real {S}=M.real {A} := by
    simp only [measureReal_def,val,image_fibres A S A ((mem S).mp hS)]
  have norm : (opts.card:ℝ)*M.real {A}=1 := by
    rw [←sum_measureReal_singleton] at source
    simpa only [Finset.sum_congr rfl equal,sum_const,nsmul_eq_mul] using source
  have pos : (0:ℝ)<opts.card := by exact_mod_cast card_pos.mpr (seed_nonempty _ (card_le_univ A))
  have atom (S : Finset V) : (seeds A.card (card_le_univ A)).real {S}=(if S∈opts then (1:ℝ)/opts.card else 0) := by
    rw [measureReal_def,seeds,PMF.toMeasure_uniformOfFinset_apply _ _ (measurableSet_singleton S),ENNReal.toReal_div]
    simp only [ENNReal.toReal_natCast,Set.mem_singleton_iff]
    change ((opts.filter (·=S)).card:ℝ)/opts.card=_
    by_cases hs : S∈opts
    · have eq : opts.filter (·=S)={S} := by ext t; simp only [mem_filter,mem_singleton]; exact ⟨And.right,fun h => ⟨h ▸ hs,h⟩⟩
      simp [eq,hs]
    · have eq : opts.filter (·=S)=∅ := filter_eq_empty_iff.mpr (fun _ h e => hs (e ▸ h))
      simp [eq,hs]
  apply Measure.ext_of_singleton; intro S
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top M {S}) (measure_ne_top _ _)).mp
  change M.real {S}=(seeds A.card (card_le_univ A)).real {S}
  rw [atom]; by_cases hs : S∈opts
  · rw [if_pos hs,equal S hs]; exact (eq_div_iff pos.ne').mpr ((mul_comm _ _).trans norm)
  · rw [if_neg hs]
    have empty : univ.filter (fun π => imageSet A π=S)=∅ := by
      apply filter_eq_empty_iff.mpr; intro π _ eq
      exact hs ((mem S).mpr (by rw [←eq]; simp [imageSet]))
    rw [measureReal_def,val,empty]; simp

end GTAll.SeedCoupling
