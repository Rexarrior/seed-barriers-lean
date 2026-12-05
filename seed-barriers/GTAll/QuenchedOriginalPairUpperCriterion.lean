import GTAll.ConditionalTerminalL2
namespace GTAll.ERCenter
open MeasureTheory Filter Topology Real GTAll.Rows GTAll.Marks GTAll.Clocks GTAll.GaussianLimit
attribute [local instance] errorSeedSpace errorSeedDiscrete

/-- At the original empirical budget the full conditional L² conclusion
is equivalent to just an upper bound on joint success of two independent
exact seed trials on the very same graph and threshold labels. The lower
bound follows from the annealed first moment and nonnegativity of the
original squared error. -/
theorem original_quenched_iff_shared_pair_upper {d : ℕ → ℝ} (c q₀ L κ x : ℝ) (cp : 0<c) (qp : 0<q₀)
    (kp : 0<κ) (kq : κ<q₀) (large : 1+16*c/q₀<L/2) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q₀≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) :
    let g n := thresholdCDF (ν n)
    let M (n : ℕ) := cutoff L n (d n)
    let k (n : ℕ) := firstGridMax (height n (d n/n) (g n)) (M n)
    let C (n : ℕ) := height n (d n/n) (g n) (k n)
    let w (n : ℕ) := sqrt (n/((ν n).real {2}*d n^3))
    let a n := ⌊C n+x*w n⌋₊
    let h n : Fin (n+1) := ⟨min (a n) n,Nat.lt_succ_of_le (min_le_right ..)⟩
    let P n := (Measure.pi (fun _ : Fin n => ν n)).prod (Measure.pi (fun _ : Address n (Fin n) => μ n))
    let θ n := seeds (V:=Fin n) (h n).val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (h n).isLt)
    let A (n : ℕ) (z : (Fin n → ℕ) × (Address n (Fin n) → Bool)) := {S | ⌈κ*n⌉₊≤(closure (graph z.2) z.1 S).card}
    let pair n := ((P n).prod ((θ n).prod (θ n))).real {z | z.2.1∈A n z.1 ∧ z.2.2∈A n z.1}
    let v := standardCDF (x/sqrt c)
    let err n := ∫ z,(conditionalTerminal (h n) ⌈κ*n⌉₊ (graph z.2) z.1-v)^2 ∂P n
    (∀ᶠ n in atTop,(h n:ℕ)=a n) ∧
    (Tendsto err atTop (𝓝 0) ↔ ∀ ε>0,∀ᶠ n in atTop,pair n<v^2+ε) := by
  intro g M k C w a h P θ A pair v err
  let m n := ((θ n).prod (P n)).real {z | z.1∈A n z.2}
  have annealed := original_annealed_window c q₀ L κ x cp qp kp kq large pos lower upper ν μ atoms edge
  have mean : Tendsto m atTop (𝓝 v) := annealed.2.1
  have identity (n) : err n=pair n-2*v*m n+v^2 := true_terminal_error_identity (h n) ⌈κ*n⌉₊ v (ν n) (μ n)
  refine ⟨annealed.1,?_,?_⟩
  · intro done ε ep
    exact ((true_variance_limit_iff_pair m pair err v mean identity).mp done).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ ep))
  · intro upperBound
    have correction := (mean.const_mul (2*v)).sub_const (v^2)
    rw [show 2*v*v-v^2=v^2 by ring] at correction
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    have hp := half_pos ep
    filter_upwards [upperBound (ε/2) hp,correction.eventually (lt_mem_nhds (sub_lt_self (v^2) hp))] with n ub lb
    have en : 0≤err n := integral_nonneg (fun _ => sq_nonneg _)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg en,identity n]
    change v^2-ε/2<2*v*m n-v^2 at lb
    linarith only [lb,ub]
end GTAll.ERCenter
