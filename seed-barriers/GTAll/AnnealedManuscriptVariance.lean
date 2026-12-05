import GTAll.AnnealedWindowScales
import GTAll.AnnealedCenterVarianceLimit

namespace GTAll.ERCenter
open Filter Topology Real MeasureTheory GTAll.Rows GTAll.Quenched

/-- The actual shifted-budget variance at the first maximizing rank, divided
by w_q². All thresholds are genuine atoms of the varying probability law.
The upper support is unrestricted and q₂ need not converge. -/
theorem manuscript_center_variance {d : ℕ → ℝ} (c q₀ L x : ℝ) (cp : 0<c) (qp : 0<q₀)
    (large : 1+16*c/q₀<L) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n, IsProbabilityMeasure (ν n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q₀≤(ν n).real {2}) :
    let q n := (ν n).real {2}
    let g n := thresholdCDF (ν n)
    let r (n : ℕ) := firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n))
    let C (n : ℕ) := height n (d n/n) (g n) (r n)
    let Q (n : ℕ) := bin (d n/n) (r n) (g n)
    let w (n : ℕ) := sqrt (n/(q n*d n^3))
    Tendsto (fun n : ℕ => ((n:ℝ)-(⌊C n+x*w n⌋₊:ℝ))*Q n*(1-Q n)/w n^2) atTop (𝓝 c) := by
  intro q g r C Q w
  have rates := component_window_rates pos lower upper
  have fifth := window_fifth_power rates.1 upper
  have inv : Tendsto (fun n => (d n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp rates.1
  obtain ⟨U,V,_,_,centers⟩ := center_bounds c q₀ L cp qp large
  have input : ∀ᶠ n in atTop,ThresholdLaw c q₀ (d n) (g n) ∧
      s (g n)=q n-(ν n).real {1} ∧ GridGeometry c q₀ L (d n) n (g n) ∧
      ∃ z,SeedCenter c q₀ L (d n) n (g n) (r n) z U V := by
    filter_upwards [atoms,fifth,rates.1.eventually centers,rates.1.eventually (grid_geometry c q₀ L cp qp large)]
      with n ha hf hc hg
    have law := threshold_law_of_atoms (ν n) ha.1 ha.2.1 ha.2.2
    obtain ⟨k,z,h⟩ := hc n hf (g n) law.1
    have eq : r n=k := first_grid_max_of_center h
    exact ⟨law.1,law.2.1,hg n hf (g n) law.1,z,eq.symm ▸ h⟩
  have qlim : Tendsto Q atTop (𝓝 0) := by
    have bound : Tendsto (fun n => 2*L/d n^2) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,←inv_pow,zero_pow (by decide : 2≠0),mul_zero] using
        (tendsto_const_nhds (x:=2*L)).mul (inv.pow 2)
    apply squeeze_zero' _ _ bound
    · filter_upwards [input] with n h
      obtain ⟨z,k⟩ := h.2.2.2
      exact (grid_response_bound h.1 h.2.2.1 (r n) k.interior.2.le).1
    · filter_upwards [input] with n h
      obtain ⟨z,k⟩ := h.2.2.2
      exact (grid_response_bound h.1 h.2.2.1 (r n) k.interior.2.le).2.1
  apply center_variance_limit (s:=fun n => s (g n)) (d:=d) cp _ qlim
  · apply width_inverse_limit _ rates.2.2
    filter_upwards [pos] with n dp
    exact ⟨dp.le,measureReal_nonneg,measureReal_le_one⟩
  · apply varying_second_atom_ratio (u:=fun n => (ν n).real {1}) qp cp rates.1
    filter_upwards [input,atoms] with n h a
    exact ⟨h.2.2.1.curv,measureReal_nonneg,h.2.1,a.2.1⟩
  · let K := 4/c*(4*L^2+c*L+24*L^2/q₀+L+2)+6*L+2
    have price : Tendsto (fun n : ℕ => K*(1/d n+d n^3/n)) atTop (𝓝 0) := by
      simpa only [one_div,zero_add,mul_zero] using (tendsto_const_nhds (x:=K)).mul (inv.add rates.2.2)
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ price
    filter_upwards [input] with n h
    obtain ⟨z,k⟩ := h.2.2.2
    exact k.variance.2
  · filter_upwards [input,pos,atoms,qlim.eventually (gt_mem_nhds zero_lt_one)] with n h hd a small
    obtain ⟨z,k⟩ := h.2.2.2
    have geom := h.2.2.1
    have ratio : 0<(n:ℝ)/(q n*d n^3) := div_pos geom.pop (mul_pos (qp.trans_le a.2.2) (pow_pos hd _))
    exact ⟨k.positive,sqrt_pos.mpr ratio,(grid_response_bound h.1 geom (r n) k.interior.2.le).1,
      small,(half_pos qp).trans_le geom.curv,sq_sqrt ratio.le⟩

end GTAll.ERCenter
