import GTAll.PrescribedGlobalSurvival
namespace GTAll.Prescribed
open Set Real Filter Topology MeasureTheory

/-- The large-height boundary of the limiting parabolic probability,
uniform over all drifts bounded above. Heights and drifts can move
together along any sequence. -/
theorem original_parabolic_heights_to_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ → Ω → ℝ)
    (paths : ∀ᵐ ω ∂P,ContinuousOn (fun t => B t ω) (Ici 0) ∧
      Tendsto (fun t => B t ω/t^2) atTop (𝓝 0))
    (x ℓ : ℕ → ℝ) (L : ℝ) (height : Tendsto x atTop atTop)
    (drift : ∀ᶠ n in atTop,ℓ n≤L) :
    Tendsto (fun n => parabolicSurvival P B (x n) (ℓ n)) atTop (𝓝 1) := by
  let E (k : ℕ) := {ω | 0<sInf ((fun t : ℝ => (k:ℝ)+B t ω-L*t+t^2/2) '' Ici 0)}
  have mono : Monotone E := by
    intro k j kj ω hk
    exact positive_minimum_mono nonempty_Ici Subset.rfl (fun t _ => by
      linarith only [show (k:ℝ)≤j by exact_mod_cast kj]) hk
  have full : (⋃ k,E k)=ᵐ[P] univ := by
    filter_upwards [paths] with ω ok
    apply propext
    refine ⟨fun _ => (show ω∈(univ : Set Ω) from trivial),fun _ => ?_⟩
    obtain ⟨N,u,_,best,_,_⟩ := global_parabolic_minimum_attained (fun t => B t ω) 0 L ok.1 ok.2
    let m := B u ω-L*u+u^2/2
    obtain ⟨k,hk⟩ := exists_nat_gt (-m)
    apply mem_iUnion.mpr
    refine ⟨k,(show 0<(k:ℝ)+m by linarith only [hk]).trans_le (le_csInf (nonempty_Ici.image _) ?_)⟩
    rintro _ ⟨t,ht,rfl⟩
    have h := best t ht
    dsimp only [m]
    linarith only [h]
  have mass := (ENNReal.tendsto_toReal (measure_ne_top P (⋃ k,E k))).comp (tendsto_measure_iUnion_atTop (μ:=P) mono)
  change Tendsto (fun k => P.real (E k)) atTop (𝓝 (P.real (⋃ k,E k))) at mass
  rw [measureReal_congr full,measureReal_univ_eq_one] at mass
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨k,hk⟩ := eventually_atTop.mp (mass.eventually (lt_mem_nhds (show 1-ε<1 by linarith only [ep])))
  filter_upwards [height.eventually_ge_atTop (k:ℝ),height.eventually_gt_atTop 0,drift] with n big xp slope
  let G := {ω | 0<sInf ((fun t : ℝ => x n+B t ω-ℓ n*t+t^2/2) '' Ici 0)}
  have inc : E k ⊆ G := by
    intro ω good
    apply positive_minimum_mono nonempty_Ici Subset.rfl _ good
    intro t ht
    have room := mul_le_mul_of_nonneg_right slope (show 0≤t from ht)
    linarith only [room,big]
  have price := (hk k le_rfl).trans_le (measureReal_mono (μ:=P) inc)
  have one : P.real G≤1 := measureReal_le_one
  rw [parabolicSurvival,if_pos xp,Real.dist_eq,abs_lt]
  change -ε<P.real G-1 ∧ P.real G-1<ε
  constructor <;> linarith only [price,one,ep]
end GTAll.Prescribed
