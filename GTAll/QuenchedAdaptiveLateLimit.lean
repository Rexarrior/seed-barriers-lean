import GTAll.QuenchedObservedLateBand
import GTAll.AnnealedFixedActivation
import GTAll.ReferenceEnvironmentFilter
namespace GTAll.ERCenter
open Set Filter Topology Real MeasureTheory ProbabilityTheory GTAll.Quenched GTAll.Marks GTAll.SeedCoupling
open scoped Classical
local instance adaptiveLateOrder (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance adaptiveLateDiscrete (n : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-- Convergence in probability of the conditional intermediate-size chance,
for any sequence of observation-selected original permutation prefixes,
including the clipped budget obtained by rounding the empirical center. -/
theorem actual_adaptive_late_probability_vanishes {d : ℕ → ℝ} (c q₀ L κ : ℝ) (cp : 0<c) (qp : 0<q₀)
    (kp : 0<κ) (kq : κ<q₀) (large : 1+16*c/q₀<L/2) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q₀≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) (k : ∀ n,PrefixObservation n → Fin (n+1)) :
    let env := referenceEnvironmentLaw ν μ
    let P n := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure.prod (env n)
    let obs n (z : Equiv.Perm (Fin n) × ReferenceInput n) := prefixObservation z.2
    let size n (z : Equiv.Perm (Fin n) × ReferenceInput n) :=
      (closure (graph z.2.2) z.2.1 (imageSet (prefixTemplate (k n (obs n z))) z.1)).card
    let Y (e : EnvironmentPoint) := (condDistrib (size e.1) (obs e.1) (P e.1) (prefixObservation e.2)).real
      (Ico ⌊L*e.1/(d e.1)^3⌋₊ ⌈κ*e.1⌉₊)
    Tendsto Y (environmentFilter env) (𝓝 0) := by
  intro env P obs size Y
  obtain ⟨b,bp,cost⟩ := observed_adaptive_prefix_late_band c q₀ L κ cp qp kp kq large
  have grow := (component_window_rates pos lower upper).1
  have tiny := (annealed_late_error_decay bp pos upper 1).add (annealed_late_error_decay bp pos upper 0)
  rw [zero_add] at tiny
  have decay : Tendsto (fun n : ℕ => 2*((n:ℝ)+1)^2*exp (-(b*n/(d n)^5))) atTop (𝓝 0) := by
    apply tiny.congr'
    exact .of_forall fun n => by dsimp; ring
  apply (environment_limit_iff env Y 0).mpr
  intro ε ep
  have absolute (n : ℕ) (z : ReferenceInput n) : |Y ⟨n,z⟩-0|=Y ⟨n,z⟩ := by rw [sub_zero,abs_of_nonneg (show 0≤Y ⟨n,z⟩ from measureReal_nonneg)]
  have bound : ∀ᶠ n in atTop,(env n).real {z | ε≤|Y ⟨n,z⟩-0|}≤2*((n:ℝ)+1)^2*exp (-(b*n/(d n)^5))/ε := by
    filter_upwards [grow.eventually cost,window_fifth_power grow upper,atoms,edge] with n h n5 a p
    simp only [absolute]
    apply (le_div_iff₀ ep).mpr
    rw [mul_comm]
    exact h n n5 (ν n) (μ n) a.1 a.2.1 a.2.2 p (k n) ε
  exact squeeze_zero' (.of_forall fun _ => measureReal_nonneg) bound (by simpa only [zero_div] using decay.div_const ε)
end GTAll.ERCenter
