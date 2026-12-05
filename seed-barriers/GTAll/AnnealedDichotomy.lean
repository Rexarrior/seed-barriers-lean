import GTAll.AnnealedIntermediateProbability

namespace GTAll.ERCenter
open Finset MeasureTheory GTAll.Marks GTAll.Clocks GTAll.Quenched Filter Topology Real
open Classical
local instance dichotomySeedSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance dichotomySeedDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- The second assertion of thm:er-window, on the original graph and with
an arbitrary independent law of seeds at each population. This includes
the manuscript's exact uniform shifted budget without requiring a CLT. -/
theorem original_terminal_dichotomy {d : ℕ → ℝ} (c q₀ L₀ κ : ℝ) (cp : 0<c) (qp : 0<q₀)
    (κp : 0<κ) (kq : κ<q₀) (large : 1+16*c/q₀<L₀/2)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (params : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧
      q₀≤(ν n).real {2} ∧ (μ n).real {true}=d n/n)
    (θ : ∀ n,Measure (Finset (Fin n))) [∀ n,IsProbabilityMeasure (θ n)] :
    Tendsto (fun n =>
      let T := Measure.pi (fun _ : Fin n => ν n)
      let P := Measure.pi (fun _ : Address n (Fin n) => μ n)
      let size (z : Finset (Fin n) × ((Fin n → ℕ) × (Address n (Fin n) → Bool))) :=
        (closure (graph z.2.2) z.2.1 z.1).card
      ((θ n).prod (T.prod P)).real {z | size z≤⌈L₀*n/(d n)^3⌉₊ ∨ ⌈κ*n⌉₊≤size z}) atTop (𝓝 1) := by
  let P n := (θ n).prod ((Measure.pi (fun _ : Fin n => ν n)).prod (Measure.pi (fun _ : Address n (Fin n) => μ n)))
  let size {n : ℕ} (z : Finset (Fin n) × ((Fin n → ℕ) × (Address n (Fin n) → Bool))) := (closure (graph z.2.2) z.2.1 z.1).card
  let E n := {z : Finset (Fin n) × ((Fin n → ℕ) × (Address n (Fin n) → Bool)) |
    ⌈L₀*n/(d n)^3⌉₊<size z ∧ size z<⌈κ*n⌉₊}
  have grows := (component_window_rates pos lower upper).1
  have n5 : ∀ᶠ n : ℕ in atTop,(d n)^5≤n := by
    filter_upwards [grows.eventually_ge_atTop 1,upper.eventually (gt_mem_nhds zero_lt_one),
      eventually_gt_atTop (0:ℕ)] with n d1 ratio nz
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    have le := ((div_lt_one (Real.rpow_pos_of_pos np _)).mp ratio).le
    exact (pow_le_pow_right₀ d1 (by decide : 5≤7)).trans ((pow_le_pow_left₀ (zero_le_one.trans d1) le 7).trans_eq
      (Real.rpow_inv_natCast_pow np.le (by decide : 7≠0)))
  obtain ⟨b,bp,uniform⟩ := intermediate_closure_probability c q₀ L₀ κ cp qp κp kq large
  have cost := annealed_late_error_decay bp pos upper 0
  simp only [pow_zero,one_mul] at cost
  have vanish : Tendsto (fun n => (P n).real (E n)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) _ cost
    filter_upwards [grows.eventually uniform,n5,params] with n h n5 alg
    exact h n n5 (ν n) (μ n) alg.1 alg.2.1 alg.2.2.1 alg.2.2.2 (θ n)
  have lim := (tendsto_const_nhds (x:=(1:ℝ))).sub vanish
  rw [sub_zero] at lim
  refine lim.congr' (Eventually.of_forall ?_)
  intro n
  have flip : {z | size z≤⌈L₀*n/(d n)^3⌉₊ ∨ ⌈κ*n⌉₊≤size z}=(E n)ᶜ := by
    ext z
    change (_ ∨ _) ↔ ¬(_ ∧ _)
    omega
  change 1-(P n).real (E n)=(P n).real {z | size z≤⌈L₀*n/(d n)^3⌉₊ ∨ ⌈κ*n⌉₊≤size z}
  rw [flip,measureReal_compl (E n).to_countable.measurableSet,measureReal_univ_eq_one]

end GTAll.ERCenter
