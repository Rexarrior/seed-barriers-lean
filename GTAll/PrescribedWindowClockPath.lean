import GTAll.PrescribedWindowOrdinaryIncrement
import GTAll.PathTheorem

namespace GTAll.Clocks
open Finset Filter Topology Set MeasureTheory GTAll.Path

/-- Clocks which ring exactly at the current time are already counted.
For each fixed finite list, all its expired indicators are constant on
some right neighborhood, including the last point of the time interval. -/
theorem ring_count_right_stable {j : ℕ} {l r : ℝ} (y : Fin j → ℝ) (t : Time l r) :
    ∀ᶠ s : Time l r in 𝓝[Ici t] t, ringCount s.val y=ringCount t.val y := by
  have bit (i : Fin j) : ∀ᶠ s : Time l r in 𝓝[Ici t] t,expired s.val (y i)=expired t.val (y i) := by
    by_cases hit : y i≤t.val
    · filter_upwards [self_mem_nhdsWithin (a:=t) (s:=Ici t)] with s hs
      have h : y i≤s.val := hit.trans hs
      simp [expired,h,hit]
    · have before : ∀ᶠ s : Time l r in 𝓝 t,s.val<y i :=
        continuous_subtype_val.continuousAt.tendsto (gt_mem_nhds (lt_of_not_ge hit))
      filter_upwards [mem_nhdsWithin_of_mem_nhds before] with s hs
      simp [expired,hit,not_le.mpr hs]
  filter_upwards [Filter.eventually_all.mpr bit] with s h
  unfold ringCount
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,h]

theorem ordinary_loss_path (j : ℕ) {l r : ℝ} (ω : (Fin j → ℝ) × ℕ) :
    Monotone (fun u => ordinaryLoss j u ω) ∧
    ∀ t : Time l r,ContinuousWithinAt (fun s : Time l r => ordinaryLoss j s.val ω) (Ici t) t := by
  constructor
  · intro u v uv
    by_cases hu : ω.2=1 ∧ 0<ringCount u ω.1
    · have hv := And.intro hu.1 (hu.2.trans_le (ring_mono _ uv))
      simp [ordinaryLoss,firstOrdinaryHit,hu,hv]
    · simp [ordinaryLoss,firstOrdinaryHit,hu]
      split_ifs <;> positivity
  · intro t
    apply tendsto_const_nhds.congr'
    filter_upwards [ring_count_right_stable ω.1 t] with s hs
    simp [ordinaryLoss,firstOrdinaryHit,hs]

theorem ordinary_loss_measurable (j : ℕ) (u : ℝ) : Measurable (ordinaryLoss j u) := by
  exact (measurable_of_countable (fun b : Bool => if b then (j:ℝ) else 0)).comp
    (first_ordinary_hit_measurable j u)

end GTAll.Clocks
