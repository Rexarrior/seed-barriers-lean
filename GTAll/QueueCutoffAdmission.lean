import GTAll.QueueCutoffScales
import GTAll.DeadlineUniformGrowth

namespace GTAll.Quenched
open Filter Topology

/-- One eventual index admits the literal rounded total-rank cutoff and
gives its deterministic size with a unit rounding allowance. -/
theorem rounded_early_cutoff {d : ℕ → ℝ} {A : ℝ} (an : 0≤A)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, 0<n ∧ 1≤d n ∧ d n/n<1 ∧
      1≤(n:ℝ)/(d n)^3 ∧ ⌈A*(n/(d n)^3)⌉₊≤n ∧
      (⌈A*(n/(d n)^3)⌉₊:ℝ)≤(A+1)*(n/(d n)^3) := by
  have cp : 0<A+1 := by linarith
  filter_upwards [eventually_gt_atTop 0,pos,deadline_uniform_growth (A+1) cp pos lower upper] with n nz dp h
  obtain ⟨d₂,_,_,_,edge,_,_,room,res⟩ := h
  let t : ℝ := n/(d n)^3
  have one : 1≤t := (le_add_of_nonneg_left an).trans res
  have tn := zero_le_one.trans one
  have rounded := (Nat.ceil_lt_add_one (mul_nonneg an tn)).le
  have rle : A*t+1≤n := by
    change (A+1)*(n:ℝ)/(d n)^3+1≤n at room
    have eq : (A+1)*(n:ℝ)/(d n)^3=(A+1)*t := by dsimp [t]; ring
    rw [eq] at room
    linarith only [room,tn]
  refine ⟨nz,by linarith only [d₂],edge,one,?_,?_⟩
  · exact Nat.cast_le.mp (rounded.trans rle)
  · exact rounded.trans (by linarith only [one])

end GTAll.Quenched
