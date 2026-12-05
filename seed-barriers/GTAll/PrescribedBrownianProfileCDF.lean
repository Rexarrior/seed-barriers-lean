import GTAll.PrescribedBrownianHeightExtremesFromMotion
import GTAll.PrescribedSurvivalParameterContinuity
namespace GTAll.Prescribed
open Set Filter Topology MeasureTheory ProbabilityTheory

/-- As a function of the initial height at each fixed slope, the original
Brownian persistence probability is a continuous probability distribution
function on the whole real line, including its printed extension by zero. -/
theorem original_brownian_profile_cdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t))
    (paths : ∀ᵐ ω ∂P,ContinuousOn (fun t => B t ω) (Ici 0) ∧ B 0 ω=0)
    (law : ∀ T : ℝ,0<T → P.map (B T)=gaussianReal 0 T.toNNReal)
    (gauss : ∀ T : ℝ,0<T → ∀ t∈Icc 0 T,P.map (fun ω => B T ω-B t ω)=gaussianReal 0 (T-t).toNNReal)
    (future : ∀ T : ℝ,0<T → ∀ t∈Icc 0 T,∀ (I : Type) [Fintype I] (s : I → ℝ), (∀ i,s i∈Icc 0 t) →
      IndepFun (fun ω i => B (s i) ω) (fun ω => B T ω-B t ω) P)
    (blocks : ∀ T : ℝ,0<T → ∀ (I J : Type) [Fintype I] [Fintype J] (s : I → ℝ) (t : J → ℝ),
      (∀ i,s i∈Icc 0 T) → (∀ j,T≤t j) →
      IndepFun (fun ω i => B (s i) ω) (fun ω j => B (t j) ω-B T ω) P)
    (ℓ : ℝ) :
    let G (x : ℝ) := parabolicSurvival P B x ℓ
    Continuous G ∧ Monotone G ∧ (∀ x,G x∈Icc 0 1) ∧ Tendsto G atBot (𝓝 0) ∧ Tendsto G atTop (𝓝 1) := by
  intro G
  have prob (x : ℝ) : G x∈Icc 0 1 := by
    dsimp only [G,parabolicSurvival]
    split
    · exact ⟨measureReal_nonneg,measureReal_le_one⟩
    · exact ⟨le_rfl,zero_le_one⟩
  have mono : Monotone G := by
    intro x y xy
    by_cases xp : 0<x
    · simp only [G,parabolicSurvival,if_pos xp,if_pos (xp.trans_le xy)]
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hx
      apply positive_minimum_mono nonempty_Ici Subset.rfl _ hx
      intro t _
      dsimp only
      linarith only [xy]
    · simpa only [G,parabolicSurvival,if_neg xp] using (prob y).1
  have below : ∀ x≤0,G x=0 := fun x hx => if_neg (not_lt.mpr hx)
  have ct := paths.mono fun _ h => h.1
  have reg := (ct.and (gaussian_path_subquadratic P B bm ct law gauss future)).and (paths.mono fun _ h => h.2)
  have inc (h : ℝ) (hp : 0<h) (I : Type) [Fintype I] (s : I → ℝ) (hs : ∀ i,h≤s i) :
      IndepFun (fun ω i => B (s i) ω-B h ω) (B h) P :=
    (blocks h hp Unit I (fun _ => h) s (fun _ => ⟨hp.le,le_rfl⟩) hs).symm.comp measurable_id (measurable_pi_apply ())
  refine ⟨continuous_iff_continuousAt.mpr ?_,mono,prob,?_,?_⟩
  · intro x
    apply tendsto_nhds_iff_seq_tendsto.mpr
    intro y hy
    rcases lt_trichotomy x 0 with neg|eq|pos
    · rw [below x neg.le]
      exact tendsto_const_nhds.congr' ((hy.eventually (gt_mem_nhds neg)).mono fun n hn => (below _ hn.le).symm)
    · subst x
      rw [below 0 le_rfl]
      exact (brownian_heights_from_motion P B bm paths law gauss future y (fun _ => ℓ) ℓ).1 hy (.of_forall fun _ => le_rfl)
    · exact brownian_persistence_parameter_limit P B bm reg law inc x ℓ pos y (fun _ => ℓ) hy tendsto_const_nhds
  · exact tendsto_const_nhds.congr' ((eventually_le_atBot (0:ℝ)).mono fun x hx => (below x hx).symm)
  · apply Filter.tendsto_iff_seq_tendsto.mpr
    intro y hy
    exact (brownian_heights_from_motion P B bm paths law gauss future y (fun _ => ℓ) ℓ).2 hy (.of_forall fun _ => le_rfl)
end GTAll.Prescribed
