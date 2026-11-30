import GTAll.ERCenterTheorem

namespace GTAll.ERCenter

open Filter
open scoped Topology

/-- Convert the manuscript regime to the uniform quantifiers in er_center. -/
theorem paper_regime {d : ℕ → ℝ} (diverges : Tendsto d atTop atTop)
    (sparse : Tendsto (fun n : ℕ => d n^5/(n:ℝ)) atTop (𝓝 0))
    {P : ℝ → ℕ → Prop} (uniform : ∀ᶠ D : ℝ in atTop,∀ n : ℕ,D^5≤n → P D n) :
    ∀ᶠ n : ℕ in atTop,P (d n) n := by
  filter_upwards [diverges.eventually uniform,sparse.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ)<1)),
    eventually_ge_atTop (1:ℕ)] with n applies ratio n1
  have nn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  exact applies n ((div_lt_one nn).mp ratio).le

end GTAll.ERCenter
