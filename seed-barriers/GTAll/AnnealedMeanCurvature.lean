import GTAll.AnnealedDiscreteCurvature

namespace GTAll.ERCenter
open GTAll GTAll.Rows Filter

/-- Early first and second mark differences on the original binomial grid.
The first price is expressed per vertex, and the signed second difference
bound is uniform over every admissible threshold law. -/
theorem early_mark_derivatives (c q L : ℝ) (cp : 0<c) (qp : 0<q) (large : 1+16*c/q<L) :
    ∀ᶠ d : ℝ in atTop,∀ n : ℕ,d^5≤n → ∀ g : ℕ → ℝ,ThresholdLaw c q d g →
    ∀ t≤cutoff L n d,
      n*(bin (d/n) (t+1) g-bin (d/n) t g)≤1+4*L ∧
      q/4≤bin (d/n) t (delta (delta g)) := by
  filter_upwards [grid_geometry c q L cp qp large,inverse_small (8*L) 2 (by decide) (q/4) (by positivity)]
    with d grid small
  intro n n5 g law t ht
  have geom := grid n n5 g law
  have dp := zero_lt_one.trans_le geom.dn
  have np := geom.pop
  have p0 := div_nonneg dp.le np.le
  have range (j : ℕ) : |g j|≤1 := by rw [abs_of_nonneg (law.support j).1]; exact (law.support j).2
  have zone (a : ℝ) (h : 0≤a) : t*(d/n)*a≤a*L/d^2 := by
    convert mul_le_mul_of_nonneg_right (geom.zone t ht) (mul_nonneg h dp.le) using 1 <;> field_simp <;> ring
  have two := bin_lipschitz p0 geom.rate.le (delta g) 4 (fun j => by
    convert GTAll.Prescribed.abs_delta range 2 j using 1; norm_num) t
  have three := bin_lipschitz p0 geom.rate.le (delta (delta g)) 8 (fun j => by
    convert GTAll.Prescribed.abs_delta range 3 j using 1; norm_num) t
  change |bin (d/n) t (delta (delta g))-s g|≤_ at three
  constructor
  · have d0 : delta g 0=(1-c/d)/d := by simp [delta,law.zero,law.first]
    rw [d0] at two
    have diff := (abs_le.mp two).2.trans (zone 4 (by norm_num))
    have slope : bin (d/n) t (delta g)≤1/d+4*L/d^2 := by
      linarith only [diff,div_le_div_of_nonneg_right (sub_le_self 1 (div_nonneg cp.le dp.le)) dp.le]
    have Lp : 0<L := by linarith only [large,div_pos (mul_pos (by norm_num : (0:ℝ)<16) cp) qp]
    have tail := div_le_self (show 0≤4*L by positivity) geom.dn
    rw [increment]
    calc
      (n:ℝ)*(d/n*bin (d/n) t (delta g)) = d*bin (d/n) t (delta g) := by field_simp
      _ ≤ d*(1/d+4*L/d^2) := mul_le_mul_of_nonneg_left slope dp.le
      _ = 1+4*L/d := by field_simp; ring
      _ ≤ 1+4*L := by linarith only [tail]
  · linarith only [(abs_le.mp three).1,zone 8 (by norm_num),small.le,geom.curv]

/-- The physical mean queue at the exact center has basin curvature at
least q_* d²/(8n), including the lattice correction for a possible tie. -/
theorem true_center_basin (c q L : ℝ) (cp : 0<c) (qp : 0<q) (large : 1+16*c/q<L) :
    ∀ᶠ d : ℝ in atTop,∀ n : ℕ,d^5≤n → ∀ g : ℕ → ℝ,ThresholdLaw c q d g →
    let M := cutoff L n d
    let k := firstGridMax (height n (d/n) g) M
    let C := height n (d/n) g k
    let Q := fun t => bin (d/n) t g
    let mean := fun t : ℕ => C+(n-C)*Q t-t
    mean k=0 ∧ ∀ t≤M,
      (q*d^2/(8*n))*|(t:ℝ)-k| *(|(t:ℝ)-k|-1)/2≤mean t := by
  classical
  filter_upwards [grid_geometry c q L cp qp large,early_mark_derivatives c q L cp qp large,
    inverse_small L 3 (by decide) (1/2) (by norm_num)] with d grid deriv small
  intro n n5 g law M k C Q mean
  have geom := grid n n5 g law
  have np := geom.pop
  have dp := zero_lt_one.trans_le geom.dn
  have h := Nat.find_spec (exists_grid_maximizer (height n (d/n) g) M)
  change Maximizes (height n (d/n) g) M k at h
  have qlt (t) : Q t<1 := no_marks _ (div_nonneg dp.le np.le) geom.rate t g law.zero (fun j => (law.support j).2)
  have q0 (t) (ht : t≤M) : 0≤Q t := (grid_response_bound law geom t ht).1
  have formula (t) : mean t=(1-Q t)*(C-height n (d/n) g t) :=
    meanQueue_seed _ _ _ _ (qlt t).ne
  have z : mean k=0 := by rw [formula]; simp [C]
  have kn := (div_le_iff₀ np).mp ((geom.zone k h.1).trans small.le)
  have Ck : C≤k := by
    change ((k:ℝ)-n*Q k)/(1-Q k)≤k
    apply (div_le_iff₀ (sub_pos.mpr (qlt k))).mpr
    nlinarith only [mul_le_mul_of_nonneg_right (show (k:ℝ)≤n by linarith only [kn,np]) (q0 k h.1)]
  have ng : (n:ℝ)/2≤n-C := by linarith only [Ck,kn]
  have curvature' (j : ℕ) (hj : j+2≤M) : q*d^2/(8*n)≤mean (j+2)-2*mean (j+1)+mean j := by
    have est := (deriv n n5 g law j (by omega)).2
    have nn := (half_pos np).le.trans ng
    have price := mul_le_mul ng (mul_le_mul_of_nonneg_left est (sq_nonneg (d/n)))
      (mul_nonneg (sq_nonneg _) (by positivity)) nn
    calc
      q*d^2/(8*n) = ((n:ℝ)/2)*((d/n)^2*(q/4)) := by field_simp; ring
      _ ≤ (n-C)*((d/n)^2*bin (d/n) j (delta (delta g))) := price
      _ = mean (j+2)-2*mean (j+1)+mean j := by
        rw [←curvature]
        dsimp only [mean,Q]
        push_cast
        ring
  refine ⟨z,fun t ht => ?_⟩
  have bd := basin_at_integer_minimum mean M k _ h.1 (fun j hj => by
    rw [z,formula]; exact mul_nonneg (sub_nonneg.mpr (qlt j).le) (sub_nonneg.mpr (h.2 j hj))) curvature' t ht
  simpa only [z,sub_zero] using bd

end GTAll.ERCenter
