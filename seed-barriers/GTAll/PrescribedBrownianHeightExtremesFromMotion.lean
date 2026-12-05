import GTAll.PrescribedBrownianGrowth
import GTAll.PrescribedHighParabolicHeights
import GTAll.PrescribedBrownianZeroHeight
import GTAll.PrescribedReverseIncrementIndependence
namespace GTAll.Prescribed
open Set MeasureTheory ProbabilityTheory Filter Topology Real

/-- Both height extremes under the laws of a standard Brownian motion
including time zero. The slope need only have the relevant one-sided
bound in each statement and the small heights may be signed. -/
theorem brownian_heights_from_motion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t))
    (paths : ∀ᵐ ω ∂P,ContinuousOn (fun t => B t ω) (Ici 0) ∧ B 0 ω=0)
    (law : ∀ T : ℝ,0<T → P.map (B T)=gaussianReal 0 T.toNNReal)
    (gauss : ∀ T : ℝ,0<T → ∀ t∈Icc 0 T,P.map (fun ω => B T ω-B t ω)=gaussianReal 0 (T-t).toNNReal)
    (future : ∀ T : ℝ,0<T → ∀ t∈Icc 0 T,∀ (I : Type) [Fintype I] (s : I → ℝ), (∀ i,s i∈Icc 0 t) →
      IndepFun (fun ω i => B (s i) ω) (fun ω => B T ω-B t ω) P)
    (x l : ℕ → ℝ) (L : ℝ) :
    (Tendsto x atTop (𝓝 0) → (∀ᶠ n in atTop,L≤l n) → Tendsto (fun n => parabolicSurvival P B (x n) (l n)) atTop (𝓝 0)) ∧
    (Tendsto x atTop atTop → (∀ᶠ n in atTop,l n≤L) → Tendsto (fun n => parabolicSurvival P B (x n) (l n)) atTop (𝓝 1)) := by
  have same : B 0=ᵐ[P] (fun _ => (0:ℝ)) := paths.mono (fun _ h => h.2)
  have zero : P.map (B 0)=Measure.dirac (0:ℝ) := by rw [Measure.map_congr same]; simp [Measure.map_const]
  have std (t : ℝ) (tn : 0≤t) : P.map (B t)=gaussianReal 0 t.toNNReal := by
    rcases tn.eq_or_lt with eq|lt
    · subst t; simpa only [Real.toNNReal_zero,gaussianReal_zero_var] using zero
    · exact law t lt
  have inc (s t : ℝ) (sn : 0≤s) (st : s≤t) :
      P.map (fun ω => B t ω-B s ω)=gaussianReal 0 (t-s).toNNReal := by
    rcases (sn.trans st).eq_or_lt with eq|tp
    · subst t
      have z : s=0 := le_antisymm st sn
      subst s; simp [Measure.map_const,gaussianReal_zero_var]
    · exact gauss t tp s ⟨sn,st⟩
  have ct := paths.mono fun _ h => h.1
  have growth := gaussian_path_subquadratic P B bm ct law gauss future
  exact ⟨original_parabolic_heights_to_zero P B bm std inc (reverse_mesh_increments_independent P B future) L x l,
    original_parabolic_heights_to_one P B (ct.and growth) x l L⟩
end GTAll.Prescribed
