import GTAll.PrescribedCompactGridPassage
namespace GTAll.Prescribed
open Set MeasureTheory Filter Topology

/-- Crossing an open wall on every time and strict positivity of a real
infimum agree up to any positive slack, even for paths with jumps.
Both implications use precisely the displayed strict inequalities. -/
theorem strict_wall_minimum_bounds {I : Type*} (S : Set I) (non : S.Nonempty) (f : I → ℝ)
    {a b : ℝ} (ab : a<b) :
    (0<sInf ((fun t => f t-b) '' S) → ∀ t∈S,b<f t) ∧
      ((∀ t∈S,b<f t) → 0<sInf ((fun t => f t-a) '' S)) := by
  constructor
  · intro good t mem
    have bd : BddBelow ((fun t => f t-b) '' S) := by
      by_contra no
      exact (ne_of_gt good) (Real.sInf_of_not_bddBelow no)
    exact sub_pos.mp (good.trans_le (csInf_le bd ⟨t,mem,rfl⟩))
  · intro good
    refine (sub_pos.mpr ab).trans_le (le_csInf (non.image _) ?_)
    rintro _ ⟨t,mem,rfl⟩
    exact sub_le_sub_right (good t mem).le _

/-- If the compact stopped probability lies between the two shifted
limiting height laws to within a vanishing bad-event probability,
continuity in the starting height proves the unshifted limit. Constants
and shrinking-wall choices remain independent of the system size. -/
theorem compact_survival_via_two_walls (p : ℕ → ℝ) (x : ℝ) (xp : 0<x) (f : ℝ → ℝ)
    (cont : ContinuousAt f x)
    (walls : ∀ δ : ℝ,0<δ → 4*δ<x → ∀ η : ℝ,0<η →
      ∀ᶠ n in atTop,f (x-3*δ)-η≤p n ∧ p n≤f (x+4*δ)+η) : Tendsto p atTop (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨v,vp,within⟩ := Metric.continuousAt_iff.mp cont (ε/2) (half_pos ep)
  let δ := min v x/8
  have dp : 0<δ := div_pos (lt_min vp xp) (by norm_num)
  have bound : 4*δ<x := by dsimp only [δ]; linarith only [min_le_right v x,xp]
  have v₃ : dist (x-3*δ) x<v := by
    rw [Real.dist_eq,show x-3*δ-x = -(3*δ) by ring,abs_neg,abs_of_nonneg (by positivity : 0≤3*δ)]
    dsimp only [δ]; linarith only [min_le_left v x,vp]
  have v₄ : dist (x+4*δ) x<v := by
    rw [Real.dist_eq,show x+4*δ-x=4*δ by ring,abs_of_nonneg (by positivity : 0≤4*δ)]
    dsimp only [δ]; linarith only [min_le_left v x,vp]
  have upper := within v₄
  have lower := within v₃
  rw [Real.dist_eq,abs_lt] at upper lower
  filter_upwards [walls δ dp bound (ε/2) (half_pos ep)] with n pbound
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [pbound.1,pbound.2,upper.2,lower.1]
end GTAll.Prescribed
