import GTAll.StandardGaps
import GTAll.PhysicalReveal
import GTAll.LopsidedSimplicity

namespace GTAll.Clocks
open Finset MeasureTheory ProbabilityTheory GTAll.Pairing GTAll.Enumeration GTAll.ClockQueue
open scoped Classical
set_option autoImplicit false

instance rank_finite (k : ℕ) : Finite (RankTape k) := by
  induction k with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ k ih => exact inferInstanceAs (Finite (Fin (endCount k+1) × RankTape k))

instance rank_singletons (k : ℕ) : MeasurableSingletonClass (RankTape k) := by
  induction k with
  | zero => exact inferInstanceAs (MeasurableSingletonClass Unit)
  | succ k ih => exact inferInstanceAs (MeasurableSingletonClass (Fin (endCount k+1) × RankTape k))

/-- The entire raw physical matching has uniform law jointly with a full
    independent array of unit-exponential waiting innovations. Its labels
    and normalized waiting times are recovered from the same clock sample. -/
theorem raw_innovations {k : ℕ} [Nonempty (Fin (endCount k))]
    {V : Type*} [Fintype V] [DecidableEq V] (owner : Fin (endCount k) → V) (R : V → ℕ) (s : Finset V)
    [MeasurableSpace (Perfect (Fin (endCount k)))] [DiscreteMeasurableSpace (Perfect (Fin (endCount k)))]
    [Nonempty (Perfect (Fin (endCount k)))] :
    ∃ J : (Fin (endCount k) → ℝ) → Perfect (Fin (endCount k)) × (Fin k → ℝ),
      MeasurePreserving J (clockProduct (endCount k)) ((PMF.uniformOfFintype (Perfect (Fin (endCount k)))).toMeasure.prod (Measure.pi (fun _ : Fin k => lifetime))) ∧
      ∀ᵐ w ∂clockProduct (endCount k),
        let p := allPairs owner R s k w
        (J w).1.val=pairMate p ∧
        (reveal (physicalRule owner R s) (J w).1 k [] univ).reverse=p ∧
        ∀ i : Fin k,((withGaps w 0 p).map Prod.snd)[i.val]?=some ((J w).2 i/((endCount k:ℝ)-1-2*(i.val:ℝ))) := by
  classical
  let E := Fin (endCount k)
  obtain ⟨F,law,records⟩ := physical_records_separate owner R s
  let P := clockProduct (endCount k)
  let public := fun z : RankTape k => rankPairs (reserveEnd owner R s) (addMark owner R s) (reserve_valid owner R s) k ∅ (Function.Embedding.refl _) z
  let graph := fun z : RankTape k => if h : Mate univ (pairMate (public z)) then (⟨pairMate (public z),h⟩ : Perfect E) else Classical.choice inferInstance
  have gm : Measurable graph := measurable_of_finite _
  have same : ∀ᵐ w ∂P,(graph (F w).1).val=pairMate (allPairs owner R s k w) := by
    filter_upwards [records] with w hw
    have eq : allPairs owner R s k w=public (F w).1 := hw.1
    have valid := (output_is_pairing owner R s k (endCount_eq k) w).1
    rw [eq] at valid ⊢
    simp only [graph,dif_pos valid]
  have fstLaw : MeasurePreserving (Prod.fst : RankTape k × WaitTape k → RankTape k)
      ((rankLaw k).prod (waitingLaw k)) (rankLaw k) := ⟨measurable_fst,by simp⟩
  let G := (rankLaw k).map graph
  have glaw : MeasurePreserving graph (rankLaw k) G := ⟨gm,rfl⟩
  have rawLaw := glaw.comp (fstLaw.comp law)
  haveI : IsProbabilityMeasure G := isProbabilityMeasure_map gm.aemeasurable
  have norm : (Fintype.card (Perfect E):ℝ)*((Nat.doubleFactorial (2*k):ℝ)/(endCount k).factorial)=1 := by
    have kp : 0<k := by
      have cp : 0<endCount k := Fintype.card_fin (endCount k) ▸ Fintype.card_pos
      rw [endCount_eq] at cp; omega
    dsimp only [E]; rw [endCount_eq]
    exact physical_normalization ⟨1,k,fun _ => 0⟩ kp
  have uniform : G=(PMF.uniformOfFintype (Perfect E)).toMeasure := by
    apply Measure.ext_of_singleton; intro f
    apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change G.real {f}=((PMF.uniformOfFintype (Perfect E)).toMeasure).real {f}
    rw [←rawLaw.measureReal_preimage (measurableSet_singleton f).nullMeasurableSet]
    have eq : ((graph ∘ Prod.fst ∘ F) ⁻¹' {f}) =ᵐ[P] {w | pairMate (allPairs owner R s k w)=f.val} := by
      filter_upwards [same] with w hw
      apply propext
      change graph (F w).1=f ↔ pairMate (allPairs owner R s k w)=f.val
      rw [←hw]; exact Subtype.ext_iff
    rw [measureReal_congr eq]
    dsimp only [P,clockProduct]
    rw [output_probability owner R s k (endCount_eq k) f.val f.property]
    rw [measureReal_def,PMF.toMeasure_uniformOfFintype_apply _ (measurableSet_singleton _),ENNReal.toReal_div]
    simp only [ENNReal.toReal_natCast]
    simp only [Fintype.card_unique,Nat.cast_one]
    apply (eq_div_iff (by positivity)).mpr
    linarith only [norm]
  let J := (Prod.map graph (standardized k)) ∘ F
  refine ⟨J,?_,?_⟩
  · rw [←uniform]
    exact (glaw.prod (standardized_law k)).comp law
  · filter_upwards [same,records] with w hg hr
    let p := allPairs owner R s k w
    let f : Perfect E := ⟨pairMate p,(output_is_pairing owner R s k (endCount_eq k) w).1⟩
    have raw : graph (F w).1=f := Subtype.ext hg
    refine ⟨hg,?_,?_⟩
    · change (reveal _ (graph (F w).1) k [] univ).reverse=_
      rw [raw]; exact raw_reveal owner R s w
    · intro i
      rw [hr.2]
      exact gap_at k _ i
end GTAll.Clocks
