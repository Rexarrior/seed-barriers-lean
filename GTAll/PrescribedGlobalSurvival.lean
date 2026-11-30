import GTAll.PrescribedGlobalAttainment
import GTAll.PrescribedBrownianCutMinimum
namespace GTAll.Prescribed
open Set Real Filter Topology MeasureTheory GTAll.Path

/-- Positivity of a real infimum is preserved when the time set shrinks
or the path increases. This includes the conditionally complete real
infimum convention used for discontinuous exceptional samples. -/
theorem positive_minimum_mono {f g : ℝ → ℝ} {S T : Set ℝ}
    (non : S.Nonempty) (inc : S⊆T) (le : ∀ t∈S,f t≤g t)
    (pos : 0<sInf (f '' T)) : 0<sInf (g '' S) := by
  have bound : BddBelow (f '' T) := by
    by_contra no
    exact (ne_of_gt pos) (Real.sInf_of_not_bddBelow no)
  apply pos.trans_le (le_csInf (non.image g) ?_)
  rintro _ ⟨t,ht,rfl⟩
  exact (csInf_le bound ⟨t,inc ht,rfl⟩).trans (le t ht)

/-- The finite-horizon persistence probabilities decrease to the printed
infinite-horizon probability. Only coordinate measurability, almost-sure
path continuity, and almost-sure subquadratic growth are used. -/
theorem compact_to_global_survival {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t))
    (x ℓ : ℝ) (xp : 0<x) (paths : ∀ᵐ ω ∂P, ContinuousOn (fun t => B t ω) (Ici 0) ∧
      Tendsto (fun t => B t ω/t^2) atTop (𝓝 0)) :
    let g (ω : Ω) (t : ℝ) := x+B t ω-ℓ*t+t^2/2
    let E (k : ℕ) := {ω | 0<sInf (g ω '' Icc 0 (k:ℝ))}
    let G := {ω | 0<sInf (g ω '' Ici 0)}
    NullMeasurableSet G P ∧ Antitone E ∧ Tendsto (fun k => P.real (E k)) atTop (𝓝 (parabolicSurvival P B x ℓ)) := by
  intro g E G
  have anti : Antitone E := by
    intro k j kj ω hj
    exact positive_minimum_mono (nonempty_Icc.mpr (Nat.cast_nonneg k))
      (Icc_subset_Icc_right (Nat.cast_le.mpr kj)) (fun _ _ => le_rfl) hj
  have fin (k : ℕ) : NullMeasurableSet (E k) P := by
    let v (ω : Ω) := ⨅ q : ℕ×ℕ,g ω (mesh (Nat.cast_nonneg (α:=ℝ) k) q.1 q.2).val
    have vm : Measurable v := Measurable.iInf (fun q =>
      (((bm _).const_add x).sub_const _).add_const _)
    have equal : v=ᵐ[P] fun ω => sInf (g ω '' Icc 0 (k:ℝ)) := by
      filter_upwards [paths] with ω good
      have cc : ContinuousOn (g ω) (Icc 0 (k:ℝ)) :=
        ((continuousOn_const.add (good.1.mono fun _ h => h.1)).sub (continuous_const.mul continuous_id).continuousOn).add
          ((continuous_id.pow 2).div_const 2).continuousOn
      simpa only [zero_add,v] using (shifted_minimum_from_countable_mesh (Nat.cast_nonneg k) (g ω) cc 0).symm
    exact nullMeasurableSet_lt aemeasurable_const (vm.aemeasurable.congr equal)
  have eq : (⋂ k,E k)=ᵐ[P] G := by
    filter_upwards [paths] with ω good
    apply propext
    constructor
    · intro survives
      obtain ⟨N,u,_,_,glob,finite⟩ := global_parabolic_minimum_attained (fun t => B t ω) x ℓ good.1 good.2
      have h : 0<sInf (g ω '' Icc 0 (N:ℝ)) := mem_iInter.mp survives N
      exact h.trans_eq ((finite N le_rfl).trans glob.symm)
    · intro survives
      exact mem_iInter.mpr (fun k => positive_minimum_mono (nonempty_Icc.mpr (Nat.cast_nonneg k))
        (fun _ h => h.1) (fun _ _ => le_rfl) survives)
  have realEq := measureReal_congr eq
  have raw := tendsto_measure_iInter_atTop (μ:=P) fin anti ⟨0,measure_ne_top _ _⟩
  have lim := (ENNReal.tendsto_toReal (measure_ne_top P (⋂ k,E k))).comp raw
  refine ⟨(NullMeasurableSet.iInter fin).congr eq,anti,?_⟩
  change Tendsto _ _ (𝓝 (P.real (⋂ k,E k))) at lim
  simpa only [parabolicSurvival,if_pos xp,realEq,G,g] using lim
end GTAll.Prescribed
