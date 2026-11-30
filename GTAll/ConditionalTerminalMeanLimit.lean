import GTAll.ConditionalTerminalMoments

namespace GTAll.ERCenter
open MeasureTheory Filter Topology Real GTAll.Rows GTAll.Marks GTAll.GaussianLimit

/-- The first moment of the actual quenched success probability satisfies
its printed Gaussian limit at the true center. This is the first of the
two moment limits used in the proof of the conditional theorem. -/
theorem original_conditional_terminal_mean {d : ℕ → ℝ} (c q₀ L κ x : ℝ) (cp : 0<c) (qp : 0<q₀)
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
    (∀ᶠ n in atTop,(h n:ℕ)=a n) ∧
    Tendsto (fun n =>
      let P := (Measure.pi (fun _ : Fin n => ν n)).prod (Measure.pi (fun _ : Address n (Fin n) => μ n))
      ∫ z,conditionalTerminal (h n) ⌈κ*n⌉₊ (graph z.2) z.1 ∂P) atTop (𝓝 (standardCDF (x/sqrt c))) := by
  intro g M k C w a h
  have lim := original_annealed_window c q₀ L κ x cp qp kp kq large pos lower upper ν μ atoms edge
  refine ⟨lim.1,lim.2.1.congr' ?_⟩
  exact .of_forall fun n => (original_terminal_moments (h n) ⌈κ*n⌉₊ (ν n) (μ n)).1.symm

end GTAll.ERCenter
