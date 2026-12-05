import GTAll.QuenchedPrintedQueueResidual
import GTAll.QuenchedBoundedEnvironmentMean
namespace GTAll.Service
open Finset Set Filter Topology Real MeasureTheory GTAll.ERCenter GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Path GTAll.Rows
open Classical
attribute [local irreducible] ordinaryPower
set_option maxHeartbeats 1300000

theorem uniform_upper_bound_from_all_selections {Ω : ℕ → Type*} [∀ n,Nonempty (Ω n)]
    (Y : ∀ n,Ω n → ℝ) (h : ∀ u : ∀ n,Ω n,Tendsto (fun n => Y n (u n)) atTop (𝓝 0)) :
    ∀ ε>0,∀ᶠ n in atTop,∀ u,Y n u<ε := by
  intro ε ep
  let choice (n : ℕ) := if bad : ∃ u,ε≤Y n u then Classical.choose bad else Classical.choice inferInstance
  filter_upwards [(h choice).eventually (gt_mem_nhds ep)] with n small u
  by_contra! fail
  have bad : ∃ u,ε≤Y n u := ⟨u,fail⟩
  exact (not_lt_of_ge (Classical.choose_spec bad)) (by simpa only [choice,dif_pos bad] using small)

/-- The mean truncated queue residual goes to zero uniformly over numerical
clock vectors. The associated orders may also depend on the frozen observation. -/
theorem printed_queue_residual_uniform_in_clock {d : ℕ → ℝ} (c qmin L B κ x : ℝ)
    (cp : 0<c) (qp : 0<qmin) (kp : 0<κ) (kq : κ<qmin)
    (large : 1+16*c/qmin<L/2) (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (reach : 8*c*(L+1)≤B) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ qmin≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (o : ∀ n,(Fin n → ℝ) → ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),EarlyServiceOrders r H) :
    let P := referenceEnvironmentLaw ν μ
    let q n := (ν n).real {2}
    let w (n : ℕ) := sqrt (n/(q n*(d n)^3))
    let g n := thresholdCDF (ν n)
    let center (n : ℕ) := height n (d n/n) (g n) (firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n)))
    let k n (_r : Fin n → ℕ) (_H : SimpleGraph (Ordinary _r)) := min ⌊center n+x*w n⌋₊ n
    let H (i : EnvironmentPoint) := (graph i.2.2).induce {v | i.2.1 v=1}
    let X (i : EnvironmentPoint) (ω : Fin i.1 → ℝ) := if hp : d i.1/i.1<1 then
      frozenQueueStatistic i.2.1 (H i) (o i.1 ω i.2.1 (H i)) ⌊B*i.1/(d i.1)^4⌋₊ (k i.1 i.2.1 (H i)) (min_le_right _ _) (w i.1) (d i.1/i.1) hp else 0
    ∀ ε>0,∀ᶠ n in atTop,∀ ω : Fin n → ℝ,(∫ e,X ⟨n,e⟩ ω ∂P n)<ε := by
  intro P q w g center k H X
  apply uniform_upper_bound_from_all_selections
  intro u
  have lim := printed_frozen_queue_residual_vanishes c qmin L B κ x cp qp kp kq large Bp largeB reach
    pos lower upper ν μ atoms edge (fun n => o n (u n))
  let Y (i : EnvironmentPoint) := X i (u i.1)
  apply bounded_environment_mean_vanishes P Y 1 (fun _ => measurable_of_countable _) _ lim
  intro i
  dsimp only [Y,X]
  split
  · rename_i edge'
    by_cases wp : 0<w i.1
    · exact frozen_queue_statistic_range _ _ _ _ _ _ wp edge'
    · have zero : w i.1=0 := le_antisymm (le_of_not_gt wp) (sqrt_nonneg _)
      simp only [frozenQueueStatistic,zero,div_zero,min_eq_right zero_le_one,integral_zero,Set.mem_Icc,le_refl,zero_le_one,and_self]
  · exact ⟨le_rfl,zero_le_one⟩
end GTAll.Service
