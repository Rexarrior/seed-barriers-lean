import GTAll.AnnealedFixedActivation
import GTAll.AnnealedFiniteMixtureLimit
import GTAll.AnnealedPermutationBudgets

namespace GTAll.ERCenter
open MeasureTheory Filter Topology Real GTAll.Rows GTAll.Marks GTAll.Quenched GTAll.GaussianLimit GTAll.Clocks GTAll.SeedCoupling
open Classical
local instance windowSeedSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance windowSeedDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
local instance windowOrderSpace {n : ℕ} : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance windowOrderDiscrete {n : ℕ} : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-- Both limits of the annealed independent-edge window on the actual
uniform seed set, iid thresholds, and undirected graph. The prefix is
clipped at n only at indices where the displayed budget is out of range;
the first conclusion proves eventual equality to that exact budget. -/
theorem original_annealed_window {d : ℕ → ℝ} (c q₀ L κ x : ℝ) (cp : 0<c) (qp : 0<q₀)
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
    let θ n := seeds (V:=Fin n) (h n) (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (h n).isLt)
    let P n := (θ n).prod ((Measure.pi (fun _ : Fin n => ν n)).prod (Measure.pi (fun _ : Address n (Fin n) => μ n)))
    let size {n : ℕ} (z : Finset (Fin n) × ((Fin n → ℕ) × (Address n (Fin n) → Bool))) := (closure (graph z.2.2) z.2.1 z.1).card
    (∀ᶠ n in atTop,(h n:ℕ)=a n) ∧
    Tendsto (fun n => (P n).real {z | ⌈κ*n⌉₊≤size z}) atTop (𝓝 (standardCDF (x/sqrt c))) ∧
    Tendsto (fun n => (P n).real {z | size z≤⌈L*n/d n^3⌉₊ ∨ ⌈κ*n⌉₊≤size z}) atTop (𝓝 1) := by
  intro g M k C w a h θ P size
  have grows := (component_window_rates pos lower upper).1
  have Lp : 0<L := by linarith only [large,div_pos (mul_pos (by norm_num : (0:ℝ)<16) cp) qp]
  have card : ∀ᶠ n in atTop,(h n:ℕ)=a n := by
    filter_upwards [grows.eventually (shifted_seed_budget_admissible c q₀ L x cp qp (by linarith)),
      window_seventh_power pos upper,atoms] with n adm n7 ha
    have law := (threshold_law_of_atoms (ν n) ha.1 ha.2.1 ha.2.2).1
    exact min_eq_left (Nat.floor_le_of_le (adm n n7 (g n) law _ ha.2.2).2)
  refine ⟨card,?_,original_terminal_dichotomy c q₀ L κ cp qp kp kq large pos lower upper ν μ
    ((atoms.and edge).mono (fun _ j => ⟨j.1.1,j.1.2.1,j.1.2.2,j.2⟩)) θ⟩
  let G n := (Measure.pi (fun _ : Fin n => ν n)).prod (Measure.pi (fun _ : Address n (Fin n) => μ n))
  let U n := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
  let S n := imageSet (prefixTemplate (h n))
  let E n (s : Equiv.Perm (Fin n)) := {z : (Fin n → ℕ) × (Address n (Fin n) → Bool) | ⌈κ*n⌉₊≤(closure (graph z.2) z.1 (S n s)).card}
  have fixed (s : ∀ n,Equiv.Perm (Fin n)) : Tendsto (fun n => (G n).real (E n (s n))) atTop (𝓝 (standardCDF (x/sqrt c))) := by
    apply original_fixed_activation_limit c q₀ L κ x cp qp kp kq large pos lower upper ν μ atoms edge (fun n => S n (s n))
    filter_upwards [card] with n hn
    simpa only [S,imageSet,Finset.card_map,prefix_template_card] using hn
  letI (n : ℕ) : IsProbabilityMeasure (G n) := by
    letI : ∀ _ : Fin n,IsProbabilityMeasure (ν n) := fun _ => inferInstance
    letI : ∀ _ : Address n (Fin n),IsProbabilityMeasure (μ n) := fun _ => inferInstance
    dsimp only [G]
    apply Measure.prod.instIsProbabilityMeasure
  letI (n : ℕ) : IsProbabilityMeasure (U n) := by dsimp [U]; infer_instance
  have mixed := triangular_finite_mixture_limit U G E (fun n s => (E n s).to_countable.measurableSet)
    (fun _ => Set.Countable.measurableSet (Set.to_countable _)) _ fixed
  refine mixed.congr' (.of_forall fun n => ?_)
  have mp : MeasurePreserving (S n) (U n) (θ n) :=
    ⟨measurable_of_countable _,original_prefix_seed_law (h n)⟩
  have realLaw := mp.prod (MeasurePreserving.id (G n))
  exact congrArg ENNReal.toReal (realLaw.measure_preimage (Set.to_countable {z | ⌈κ*n⌉₊≤size z}).measurableSet.nullMeasurableSet)

end GTAll.ERCenter
