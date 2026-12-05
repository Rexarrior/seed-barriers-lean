import GTAll.RankBounds

set_option autoImplicit false

namespace GTAll.HitTimes
open scoped Classical
open Finset Fintype GTAll.Marks MeasureTheory

def timeCategory (H : ℕ) (x : Row H) : Fin (H+2) :=
  ⟨firstExcess (fun t => crossed t x=true) H,Nat.lt_succ_of_le (min'_le _ _ (mem_insert_self _ _))⟩

def rankSet (H t : ℕ) : Finset (Fin (H+2)) := univ.filter (fun j => j.val≤t)

theorem rank_sets_mono (H : ℕ) : Monotone (rankSet H) :=
  fun _ _ h _ mem => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp mem).2).trans h⟩

theorem category_hit (H t : ℕ) (ht : t≤H) (x : Row H) :
    timeCategory H x ∈ rankSet H t ↔ crossed t x=true := by
  simp only [rankSet,mem_filter,mem_univ,true_and,timeCategory]
  constructor
  · intro h
    have prior := hit_at_first (fun j => crossed j x=true) (h.trans ht)
    apply decide_eq_true
    apply (of_decide_eq_true prior).trans
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hi).2.1).trans_le h,(mem_filter.mp hi).2.2⟩
  · exact first_le_of_hit (fun j => crossed j x=true) ht

noncomputable def categoryLaw (H : ℕ) (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ] :=
  (rowLaw H ν μ).map (timeCategory H)
instance (H : ℕ) (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (categoryLaw H ν μ) := by
  haveI : IsProbabilityMeasure (rowLaw H ν μ) := by unfold rowLaw; infer_instance
  exact isProbabilityMeasure_map (measurable_of_countable (timeCategory H)).aemeasurable

theorem category_parameter (H t : ℕ) (ht : t≤H) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    mass (fun x => (categoryLaw H ν μ).real {x}) (rankSet H t)=(hitLaw t H ν μ).real {true} := by
  haveI : IsProbabilityMeasure (rowLaw H ν μ) := by unfold rowLaw; infer_instance
  unfold mass
  rw [sum_measureReal_singleton]
  change ((rowLaw H ν μ).map (timeCategory H) (rankSet H t:Set _)).toReal=((rowLaw H ν μ).map (crossed t) {true}).toReal
  rw [Measure.map_apply (measurable_of_countable _) (rankSet H t).measurableSet,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton true)]
  congr 2; ext x
  exact category_hit H t ht x

end GTAll.HitTimes
