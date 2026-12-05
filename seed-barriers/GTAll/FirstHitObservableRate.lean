import GTAll.PrescribedIntegratedFirstHitIntensity
import Mathlib.MeasureTheory.Integral.Prod
namespace GTAll.Clocks
open MeasureTheory Set Finset Filter Topology Real
open Classical

theorem first_hit_event_iff (j : ℕ) (u : ℝ) (z : (Fin j → ℝ) × ℕ) :
    z∈rowHit j u ↔ z.2=1 ∧ ∃ i,z.1 i≤u := by
  simp [rowHit,firstOrdinaryHit,ringCount,Finset.card_pos,Finset.Nonempty,expired]

theorem first_hit_observed_at (j : ℕ) {s t : ℝ} (st : s≤t) :
    MeasurableSet[firstHitHistory j t] (rowHit j s) := measurableSet_filtrationOfSet _ t st

/-- For every fixed horizon t the masked instantaneous rate can be integrated
using only the first-hit observations through t. -/
theorem truncated_survival_measurable (j : ℕ) (t : ℝ) :
    @MeasurableSet (ℝ × ((Fin j → ℝ) × ℕ)) (MeasurableSpace.prod (borel ℝ) (firstHitHistory j t))
      {p | p.2∉rowHit j (min p.1 t)} := by
  letI : MeasurableSpace ((Fin j → ℝ) × ℕ) := firstHitHistory j t
  have openSurv (z : (Fin j → ℝ) × ℕ) : IsOpen {x : ℝ | z∉rowHit j (min x t)} := by
    by_cases label : z.2=1
    · rw [show {x : ℝ | z∉rowHit j (min x t)}=⋂ i : Fin j,{x : ℝ | min x t<z.1 i} by
          ext x;simp only [mem_setOf_eq,first_hit_event_iff,label,true_and,not_exists,not_le,mem_iInter]]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_id.min continuous_const) continuous_const
    · simp [first_hit_event_iff,label]
  have eq : {p : ℝ × ((Fin j → ℝ) × ℕ) | p.2∉rowHit j (min p.1 t)}=
      ⋃ q : ℚ,(Iio (q:ℝ)) ×ˢ (rowHit j (min (q:ℝ) t))ᶜ := by
    ext ⟨x,z⟩
    constructor
    · intro h
      obtain ⟨l,u,xlu,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((openSurv z).mem_nhds h)
      obtain ⟨q,xq,qu⟩ := exists_rat_btwn xlu.2
      exact mem_iUnion.mpr ⟨q,xq,sub ⟨xlu.1.trans xq,qu⟩⟩
    · intro h
      obtain ⟨q,xq,no⟩ := mem_iUnion.mp h
      intro yes
      exact no ((first_hit_event_iff ..).mpr (by
        obtain ⟨lab,i,hi⟩ := (first_hit_event_iff ..).mp yes
        exact ⟨lab,i,hi.trans (min_le_min_right _ (le_of_lt xq))⟩))
  rw [eq]
  exact MeasurableSet.iUnion fun q => measurableSet_Iio.prod (first_hit_observed_at j (min_le_right _ _)).compl

noncomputable def firstRowRate (j : ℕ) (q u : ℝ) (z : (Fin j → ℝ) × ℕ) : ℝ :=
  if z∈rowHit j u then 0 else firstHitHazard j q (max 0 u)

theorem first_rate_bounds (j : ℕ) {q : ℝ} (qn : 0≤q) (qu : q≤1) (u : ℝ) (z : (Fin j → ℝ) × ℕ) :
    0≤firstRowRate j q u z ∧ firstRowRate j q u z≤q*j := by
  unfold firstRowRate
  split
  · exact ⟨le_rfl,mul_nonneg qn (Nat.cast_nonneg _)⟩
  · exact (physical_first_hit_hazard_bound j qn qu (le_max_left _ _)).2

theorem first_rate_measurable (j : ℕ) (q : ℝ) :
    Measurable (fun p : ℝ × ((Fin j → ℝ) × ℕ) => firstRowRate j q p.1 p.2) := by
  have hits : MeasurableSet {p : ℝ × ((Fin j → ℝ) × ℕ) | p.2∈rowHit j p.1} := by
    rw [show {p : ℝ × ((Fin j → ℝ) × ℕ) | p.2∈rowHit j p.1}=
        {p | p.2.2=1} ∩ ⋃ i : Fin j,{p | p.2.1 i≤p.1} by ext;simp [first_hit_event_iff]]
    exact ((measurable_snd.comp measurable_snd) (measurableSet_singleton _)).inter
      (MeasurableSet.iUnion fun i => measurableSet_le ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)) measurable_fst)
  apply Measurable.ite hits measurable_const
  unfold firstHitHazard firstHitCDF firstHitDensity
  fun_prop

noncomputable def firstRowExposure (j : ℕ) (q t : ℝ) (z : (Fin j → ℝ) × ℕ) := ∫ u in (0:ℝ)..t,firstRowRate j q u z

theorem first_exposure_observed (j : ℕ) (q : ℝ) (t : NNReal) :
    StronglyMeasurable[firstHitHistory j t] (firstRowExposure j q t) := by
  letI : MeasurableSpace ((Fin j → ℝ) × ℕ) := firstHitHistory j t
  let f (p : ℝ × ((Fin j → ℝ) × ℕ)) := if p.2∉rowHit j (min p.1 t) then firstHitHazard j q (max 0 p.1) else 0
  have fm : Measurable f := by
    apply Measurable.ite (truncated_survival_measurable j t) _ measurable_const
    unfold firstHitHazard firstHitCDF firstHitDensity
    fun_prop
  have eq (z : (Fin j → ℝ) × ℕ) : firstRowExposure j q t z=∫ u in Ioc (0:ℝ) (t:ℝ),f (u,z) := by
    rw [firstRowExposure,intervalIntegral.integral_of_le t.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    simp [f,firstRowRate,min_eq_left hu.2]
  rw [funext eq]
  exact fm.stronglyMeasurable.integral_prod_left'
end GTAll.Clocks
