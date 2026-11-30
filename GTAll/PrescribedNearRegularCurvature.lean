import GTAll.PrescribedDegree
namespace GTAll.Prescribed
open Set Filter Topology Real

/-- Size-biased normalized second factorial moment between the extremal
original degree bounds. The width can depend on the population. -/
theorem normalized_factorial_moment_bounds {ι : Type*} [Fintype ι] (j : ι → ℕ) {d w : ℝ}
    (dp : 0<d) (room : w+2≤d) (avg : mean (fun i => (j i:ℝ))=d) (width : ∀ i,|(j i:ℝ)-d|≤w) :
    moment j d 2/d^2∈Icc ((1-w/d-2/d)^2) ((1+w/d)^2) := by
  have lower : 0≤d-w-2 := by linarith only [room]
  have env : moment j d 2∈Icc ((d-w-2)^2) ((d+w)^2) := by
    apply mix_bound (fun i => by unfold weight; positivity) (weight_sum dp avg)
    intro i
    obtain ⟨lo,hi⟩ := abs_le.mp (width i)
    have jp : 1≤j i := by
      have sm : (1:ℝ)≤j i := by linarith only [room,lo]
      exact_mod_cast sm
    rw [Nat.cast_descFactorial_two,Nat.cast_sub jp,Nat.cast_one]
    constructor
    · rw [sq]
      exact mul_le_mul (by linarith) (by linarith) lower (by linarith)
    · rw [sq]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have l : (1-w/d-2/d)^2=(d-w-2)^2/d^2 := by field_simp
  have u : (1+w/d)^2=(d+w)^2/d^2 := by field_simp
  rw [l,u]
  exact ⟨div_le_div_of_nonneg_right env.1 (sq_nonneg _),div_le_div_of_nonneg_right env.2 (sq_nonneg _)⟩

/-- Exact curvature asymptotics for arbitrary relative degree spread
tending to zero when the second threshold difference has a limit. -/
theorem near_regular_curvature_limit (j : ∀ n : ℕ,Fin n → ℕ) (d w : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (a : ℝ)
    (dg : Tendsto d atTop atTop) (narrow : Tendsto (fun n => w n/d n) atTop (𝓝 0))
    (degrees : ∀ᶠ n in atTop,mean (fun i => (j n i:ℝ))=d n ∧ ∀ i,|(j n i:ℝ)-d n|≤w n)
    (mass : Tendsto (fun n => g n 2-2*g n 1) atTop (𝓝 a)) :
    Tendsto (fun n => K (j n) (d n) (g n)/d n^2) atTop (𝓝 a) := by
  have two : Tendsto (fun n => 2/d n) atTop (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop dg
  have bounds : ∀ᶠ n in atTop,moment (j n) (d n) 2/d n^2∈Icc ((1-w n/d n-2/d n)^2) ((1+w n/d n)^2) := by
    filter_upwards [degrees,dg.eventually_gt_atTop 4,narrow.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
      with n test large slim
    have dp : 0<d n := by linarith
    have room := (div_lt_iff₀ dp).mp slim
    exact normalized_factorial_moment_bounds (j n) dp (by linarith) test.1 test.2
  have core : Tendsto (fun n => moment (j n) (d n) 2/d n^2) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _ (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)
    · simpa only [sub_zero,one_pow] using (((tendsto_const_nhds (x:=(1:ℝ))).sub narrow).sub two).pow 2
    · simpa only [add_zero,one_pow] using ((tendsto_const_nhds (x:=(1:ℝ))).add narrow).pow 2
  simpa only [K,mul_one,mul_div_assoc] using mass.mul core
end GTAll.Prescribed
