import GTAll.PhysicalHitRanks

set_option autoImplicit false

namespace GTAll.HitTimes
open scoped Classical
open Finset Fintype MeasureTheory GTAll.Marks

theorem row_count_prefix {t H : ℕ} (ht : t≤H) (b : Fin H → Bool) :
    rowCount t (fun i : Fin t => b (Fin.castLE ht i))=rowCount t b := by
  apply card_bij (fun i _ => Fin.castLE ht i)
  · intro i hi; exact mem_filter.mpr ⟨mem_univ _,i.isLt,(mem_filter.mp hi).2.2⟩
  · exact fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin H → ℕ) h)
  · intro j hj
    obtain ⟨ltj,yes⟩ := (mem_filter.mp hj).2
    exact ⟨⟨j.val,ltj⟩,mem_filter.mpr ⟨mem_univ _,ltj,yes⟩,Fin.ext rfl⟩

theorem rank_parameter {t H : ℕ} (ht : t≤H) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    mass (fun x => (categoryLaw H ν μ).real {x}) (rankSet H t)=
      (ν.prod (binomLaw (Fin t) μ)).real {z | z.1≤z.2} := by
  rw [category_parameter H t ht]
  have hr : MeasurePreserving (rowCount (n:=H) t) _ _ :=
    ⟨measurable_of_countable _,row_count_law μ t ht⟩
  have hp := (MeasurePreserving.id ν).prod hr
  change ((hitLaw t H ν μ) {true}).toReal=_
  rw [hit_parameter]
  exact congrArg ENNReal.toReal (hp.measure_preimage (MeasurableSet.of_discrete : MeasurableSet {z : ℕ × ℕ | z.1≤z.2}).nullMeasurableSet)

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

theorem category_count (S : Finset V) (H t : ℕ) (ht : t≤H) (z : (V → ℕ) × Innovations n V) :
    (univ.filter (fun i : {v // v∉S} => categories S H z i∈rankSet H t)).card=
      lastingCount S z.1 (fullTape S z.1 z.2) t := by
  unfold lastingCount nonseedCount
  congr 1; ext i
  simp only [mem_filter,mem_univ,true_and,categories,category_hit H t ht,crossed,decide_eq_true_eq]
  change (z.1 i.val≤rowCount t (fun j : Fin H => fullTape S z.1 z.2 (j.val,i.val))) ↔
      z.1 i.val≤rowCount t (fun j : Fin t => fullTape S z.1 z.2 (j.val,i.val))
  rw [←row_count_prefix ht (fun j : Fin H => fullTape S z.1 z.2 (j.val,i.val))]; rfl

theorem aggregate_count {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    (p : X → ℝ) (s : Finset X) (w : I → X) :
    aggregate p s w=((univ.filter (fun i => w i∈s)).card:ℝ)-Fintype.card I*mass p s := by
  simp [aggregate,score,sum_sub_distrib,sum_boole]

end GTAll.HitTimes
