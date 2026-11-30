import GTAll.QuenchedOriginalSharedPairSignPrice
namespace GTAll.ERCenter
open Set MeasureTheory GTAll.Marks GTAll.Clocks
open scoped Classical symmDiff

/-- Both trials retain the very same realization of all shared data,
including any continuous delays. Only the two exact seed sets are drawn
independently. Joint-event disagreement costs at most twice the error of
the one-trial coupling, without any independence between the two errors. -/
theorem two_shared_trials_mismatch {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (k : Fin (n+1)) (A J : Set (Ω × Finset (Fin n))) (am : MeasurableSet A) (jm : MeasurableSet J) :
    let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
    let pair (E : Set (Ω × Finset (Fin n))) :=
      {z : Ω × (Finset (Fin n) × Finset (Fin n)) | (z.1,z.2.1)∈E ∧ (z.1,z.2.2)∈E}
    (P.prod (σ.prod σ)).real (pair A ∆ pair J)≤2*(P.prod σ).real (A ∆ J) := by
  intro σ pair
  let first := Prod.map (id : Ω → Ω) (Prod.fst : Finset (Fin n) × Finset (Fin n) → Finset (Fin n))
  let second := Prod.map (id : Ω → Ω) (Prod.snd : Finset (Fin n) × Finset (Fin n) → Finset (Fin n))
  have fstlaw : MeasurePreserving Prod.fst (σ.prod σ) σ := ⟨measurable_fst,by simp⟩
  have sndlaw : MeasurePreserving Prod.snd (σ.prod σ) σ := ⟨measurable_snd,by simp⟩
  let D := A ∆ J
  have md : MeasurableSet D := am.symmDiff jm
  have firstlaw := (MeasurePreserving.id P).prod fstlaw
  have secondlaw := (MeasurePreserving.id P).prod sndlaw
  have firstMass : (P.prod (σ.prod σ)).real (first ⁻¹' D)=(P.prod σ).real D :=
    congrArg ENNReal.toReal (firstlaw.measure_preimage md.nullMeasurableSet)
  have secondMass : (P.prod (σ.prod σ)).real (second ⁻¹' D)=(P.prod σ).real D :=
    congrArg ENNReal.toReal (secondlaw.measure_preimage md.nullMeasurableSet)
  have inc : pair A ∆ pair J ⊆ first ⁻¹' D ∪ second ⁻¹' D := by
    rintro ⟨z,x,y⟩
    simp only [D,pair,first,second,Set.mem_symmDiff,Set.mem_union,Set.mem_preimage,Set.mem_setOf_eq,Prod.map_apply,id_eq]
    tauto
  apply (measureReal_mono inc).trans ((measureReal_union_le _ _).trans_eq ?_)
  rw [firstMass,secondMass,two_mul]
end GTAll.ERCenter
