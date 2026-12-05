import GTAll.FirstHitJointQuadratic
import GTAll.FirstHitIndependentMaximal
namespace GTAll.Clocks
open MeasureTheory ProbabilityTheory Filter Set Topology Finset Real
open Classical

noncomputable def firstRowNet (j : ℕ) (q : ℝ) (t : NNReal) (z : (Fin j → ℝ) × ℕ) :=
  rowHitCount j t z-firstRowExposure j q t z

theorem first_hit_count_right (j : ℕ) (t : NNReal) (z : (Fin j → ℝ) × ℕ) :
    ContinuousWithinAt (fun s : NNReal => rowHitCount j s z) (Ici t) t := by
  by_cases hit : z∈rowHit j t
  · apply (continuousWithinAt_const (b:=(1:ℝ)) (s:=Ici t) (x:=t)).congr_of_eventuallyEq_of_mem _ (le_refl t)
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨lab,i,yes⟩ := (first_hit_event_iff ..).mp hit
    have yes := (first_hit_event_iff j s z).mpr ⟨lab,i,yes.trans (show (t:ℝ)≤s from hs)⟩
    simp [rowHitCount,yes]
  · apply (continuousWithinAt_const (b:=(0:ℝ)) (s:=Ici t) (x:=t)).congr_of_eventuallyEq_of_mem _ (le_refl t)
    by_cases lab : z.2=1
    · have low (i) : (t:ℝ)<z.1 i := lt_of_not_ge fun bad => hit ((first_hit_event_iff ..).mpr ⟨lab,i,bad⟩)
      have near : ∀ᶠ s : NNReal in 𝓝 t,∀ i : Fin j,(s:ℝ)<z.1 i := Filter.eventually_all.mpr (fun i =>
        NNReal.continuous_coe.continuousAt.tendsto.eventually (gt_mem_nhds (low i)))
      filter_upwards [near.filter_mono nhdsWithin_le_nhds] with s hs
      have no : z∉rowHit j s := fun h => by obtain ⟨_,i,le⟩ := (first_hit_event_iff ..).mp h;exact (not_le_of_gt (hs i)) le
      simp [rowHitCount,no]
    · exact .of_forall fun s => by simp [rowHitCount,Set.indicator_apply,first_hit_event_iff,lab]

theorem first_hit_cell_moments (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] (s t : NNReal) (st : s≤t) :
    let P := clockRowLaw j ν
    let q := ν.real {1}
    let Z := firstRowNet j q
    let D := fun z => Z t z-Z s z
    Measurable D ∧ (∫ z,D z ∂P)=0 ∧ variance D P≤q*j*((t:ℝ)-(s:ℝ)) ∧
      (∀ z,|D z|≤max 1 (q*j*((t:ℝ)-(s:ℝ)))) ∧
      (∀ z,∀ v : NNReal,ContinuousWithinAt (fun u => Z u z) (Ici v) v) := by
  intro P q Z D
  let A := fun (u : NNReal) => firstRowExposure j q u
  let f := rowHitFiltration j
  obtain ⟨mart,square,_,paths⟩ := original_row_first_hit_predictable_bracket j ν
  change Martingale Z f P at mart
  change Martingale (fun u z => (Z u z)^2-A u z) f P at square
  have rate := first_row_exposure_increments j (show 0≤q from measureReal_nonneg) (show q≤1 from measureReal_le_one)
  have bounds (u : NNReal) (z) : |Z u z|≤1+(q*j)*u := by
    have lim := rate z 0 u (zero_le _)
    change 0≤A u z-A 0 z ∧ A u z-A 0 z≤q*j*((u:ℝ)-0) at lim
    simp only [show A 0 z=0 from (paths z).1,sub_zero] at lim
    change |rowHitCount j u z-A u z|≤_
    by_cases h : z∈rowHit j u <;> simp only [rowHitCount,Set.indicator_apply,h,if_true,if_false] <;>
      apply abs_le.mpr <;> constructor <;> linarith only [lim.1,lim.2]
  have mixed (u v) : Integrable (Z u*Z v) P := by
    apply (integrable_const ((1+(q*j)*u)*(1+(q*j)*v))).mono' ((mart.integrable u).aestronglyMeasurable.mul (mart.integrable v).aestronglyMeasurable)
    exact .of_forall fun z => (abs_mul _ _).le.trans (mul_le_mul (bounds u z) (bounds v z) (abs_nonneg _) ((abs_nonneg _).trans (bounds u z)))
  have sqi u : Integrable (fun z => (Z u z)^2) P := by simpa only [sq,Pi.mul_apply] using mixed u u
  have ai (u : NNReal) : Integrable (A u) P := by
    have eq : A u=fun z => (Z u z)^2-((Z u z)^2-A u z) := by funext z;ring
    rw [eq];exact (sqi u).sub (square.integrable u)
  have mD : Measurable D := (((mart.adapted t).mono (f.le t)).sub ((mart.adapted s).mono (f.le s))).measurable
  have zero : (∫ z,D z ∂P)=0 := by
    have same := mart.setIntegral_eq st (@MeasurableSet.univ _ (f s))
    simp only [setIntegral_univ] at same
    dsimp only [D];rw [integral_sub (mart.integrable t) (mart.integrable s),same,sub_self]
  refine ⟨mD,zero,?_,?_,?_⟩
  · have var := square_increment_set_expectation P f Z mart mixed st Set.univ (@MeasurableSet.univ _ (f s))
    have same := square.setIntegral_eq st (@MeasurableSet.univ _ (f s))
    simp only [setIntegral_univ] at var same
    rw [integral_sub (sqi s) (ai s),integral_sub (sqi t) (ai t)] at same
    have sup := integral_mono ((ai t).sub (ai s)) (integrable_const (q*j*((t:ℝ)-(s:ℝ)))) (fun z => (rate z s t st).2)
    simp only [Pi.sub_apply,integral_sub (ai t) (ai s),integral_const,measureReal_univ_eq_one,one_smul] at sup
    rw [variance_of_integral_eq_zero mD.aemeasurable zero]
    change (∫ z,(Z t z-Z s z)^2 ∂P)≤_
    linarith only [var,same,sup]
  · intro z
    have pos := rate z s t st
    change 0≤A t z-A s z ∧ A t z-A s z≤q*j*((t:ℝ)-(s:ℝ)) at pos
    have indicators : 0≤rowHitCount j t z-rowHitCount j s z ∧ rowHitCount j t z-rowHitCount j s z≤1 := by
      by_cases early : z∈rowHit j s
      · obtain ⟨lab,i,b⟩ := (first_hit_event_iff ..).mp early
        have late := (first_hit_event_iff j t z).mpr ⟨lab,i,b.trans (show (s:ℝ)≤t from st)⟩
        simp [rowHitCount,early,late]
      · by_cases late : z∈rowHit j t <;> simp [rowHitCount,late,early]
    change |(rowHitCount j t z-A t z)-(rowHitCount j s z-A s z)|≤_
    exact abs_le.mpr ⟨by linarith only [pos.2,indicators.1,le_max_right 1 (q*j*((t:ℝ)-(s:ℝ)))],
      by linarith only [pos.1,indicators.2,le_max_left 1 (q*j*((t:ℝ)-(s:ℝ)))]⟩
  · intro z v
    exact (first_hit_count_right j v z).sub (paths z).2.1.continuousAt.continuousWithinAt
end GTAll.Clocks
