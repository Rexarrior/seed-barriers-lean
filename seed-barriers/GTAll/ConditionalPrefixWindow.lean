import GTAll.ConditionalFirstPrefix

namespace GTAll.ERCenter
open MeasureTheory Filter Topology Real GTAll.Rows GTAll.Marks GTAll.Clocks GTAll.Quenched GTAll.GaussianLimit
local instance prefixWindowSeedSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance prefixWindowSeedDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
local instance prefixWindowOrderSpace {n : ℕ} : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance prefixWindowOrderDiscrete {n : ℕ} : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-- CDF of the first successful budget itself, on a single independent
uniform permutation and the original graph. The same first-hit random
variable is used for all real thresholds x. -/
theorem original_prefix_centered_cdf {d : ℕ → ℝ} (c q₀ L κ : ℝ) (cp : 0<c) (qp : 0<q₀)
    (kp : 0<κ) (kq : κ<q₀) (large : 1+16*c/q₀<L/2) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q₀≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) :
    let g n := thresholdCDF (ν n)
    let k (n : ℕ) := firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n))
    let C (n : ℕ) := height n (d n/n) (g n) (k n)
    let w (n : ℕ) := sqrt (n/((ν n).real {2}*d n^3))
    let P n := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure.prod
      ((Measure.pi (fun _ : Fin n => ν n)).prod (Measure.pi (fun _ : Address n (Fin n) => μ n)))
    ∀ x : ℝ,Tendsto (fun n => (P n).real {z |
      ((firstPrefixHit (graph z.2.2) z.2.1 z.1 ⌈κ*n⌉₊:ℝ)-C n)/w n≤x}) atTop (𝓝 (standardCDF (x/sqrt c))) := by
  intro g k C w P x
  let a n := ⌊C n+x*w n⌋₊
  let h n : Fin (n+1) := ⟨min (a n) n,Nat.lt_succ_of_le (min_le_right ..)⟩
  have lim := original_annealed_window c q₀ L κ x cp qp kp kq large pos lower upper ν μ atoms edge
  have Lp : 0<L := by linarith only [large,div_pos (mul_pos (by norm_num : (0:ℝ)<16) cp) qp]
  have grows := (component_window_rates pos lower upper).1
  refine lim.2.1.congr' ?_
  filter_upwards [lim.1,grows.eventually (shifted_seed_budget_admissible c q₀ L x cp qp (by linarith)),
    window_seventh_power pos upper,atoms,pos,eventually_gt_atTop (0:ℕ)] with n hn adm n7 ha dp nz
  have law := (threshold_law_of_atoms (ν n) ha.1 ha.2.1 ha.2.2).1
  have budget : 0≤C n+x*w n := (adm n n7 (g n) law _ ha.2.2).1
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have wp : 0<w n := sqrt_pos.mpr (div_pos np (mul_pos (qp.trans_le ha.2.2) (pow_pos dp _)))
  have flip := first_prefix_probability (h n) ⌈κ*n⌉₊ (ν n) (μ n)
  refine flip.symm.trans ?_
  apply congrArg (P n).real
  ext z
  let j := firstPrefixHit (graph z.2.2) z.2.1 z.1 ⌈κ*n⌉₊
  change j≤(h n).val ↔ ((j:ℝ)-C n)/w n≤x
  change (h n).val=a n at hn
  rw [hn,div_le_iff₀ wp]
  dsimp only [a]
  rw [Nat.le_floor_iff budget]
  constructor <;> intro hj <;> linarith only [hj]

end GTAll.ERCenter
