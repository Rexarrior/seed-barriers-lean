import GTAll.WindowResidualConditional
import GTAll.ConditionalTerminalMeanLimit

namespace GTAll.ERCenter
open MeasureTheory Filter Topology Real GTAll.Marks GTAll.Rows GTAll.Clocks GTAll.GaussianLimit
local instance accessiblePairSeedSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance accessiblePairSeedDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Any two ordered accessible fractions have asymptotically indistinguishable
conditional terminal probabilities in mean square on the same graph.
Taking either fraction equal to one half covers targets on both sides. -/
theorem original_two_accessible_targets {d : ℕ → ℝ} (c q₀ L κ κ' x : ℝ) (cp : 0<c) (qp : 0<q₀)
    (kp : 0<κ) (ord : κ≤κ') (kq : κ'<q₀) (large : 1+16*c/q₀<L/2)
    (pos : ∀ᶠ n in atTop,0<d n) (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q₀≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) :
    let g n := thresholdCDF (ν n)
    let M (n : ℕ) := cutoff L n (d n)
    let j (n : ℕ) := firstGridMax (height n (d n/n) (g n)) (M n)
    let C (n : ℕ) := height n (d n/n) (g n) (j n)
    let w (n : ℕ) := sqrt (n/((ν n).real {2}*d n^3))
    let k (n : ℕ) : Fin (n+1) := ⟨min ⌊C n+x*w n⌋₊ n,Nat.lt_succ_of_le (min_le_right ..)⟩
    let P (n : ℕ) := (Measure.pi (fun _ : Fin n => ν n)).prod (Measure.pi (fun _ : Address n (Fin n) => μ n))
    let q (n h : ℕ) (z : (Fin n → ℕ) × (Address n (Fin n) → Bool)) := conditionalTerminal (k n) h (graph z.2) z.1
    Tendsto (fun n => ∫ z,(q n ⌈κ*n⌉₊ z-q n ⌈κ'*n⌉₊ z)^2 ∂P n) atTop (𝓝 0) := by
  intro g M j C w k P q
  have one := (original_annealed_window c q₀ L κ x cp qp kp (ord.trans_lt kq) large pos lower upper ν μ atoms edge).2.1
  have two := (original_annealed_window c q₀ L κ' x cp qp (kp.trans_le ord) kq large pos lower upper ν μ atoms edge).2.1
  have gap := one.sub two
  rw [sub_self] at gap
  apply squeeze_zero' (.of_forall fun n => integral_nonneg (fun _ => sq_nonneg _)) _ gap
  apply Filter.Eventually.of_forall
  intro n
  have nh := Nat.cast_nonneg (α:=ℝ) n
  have left : ⌈κ*n⌉₊≤⌈κ'*n⌉₊ := Nat.ceil_mono (mul_le_mul_of_nonneg_right ord nh)
  let θ := seeds (V:=Fin n) (k n).val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (k n).isLt)
  letI : IsProbabilityMeasure (P n) := Measure.prod.instIsProbabilityMeasure _ _
  letI : IsProbabilityMeasure θ := by dsimp only [θ]; infer_instance
  let T (y : Finset (Fin n) × ((Fin n → ℕ) × (Address n (Fin n) → Bool))) := (closure (graph y.2.2) y.2.1 y.1).card
  let E (h : ℕ) := {y | h≤T y}
  have incl : E ⌈κ'*n⌉₊⊆E ⌈κ*n⌉₊ := fun _ h => left.trans h
  change _≤(θ.prod (P n)).real (E ⌈κ*n⌉₊)-(θ.prod (P n)).real (E ⌈κ'*n⌉₊)
  rw [←measureReal_diff incl (E ⌈κ'*n⌉₊).to_countable.measurableSet]
  apply (original_residual_conditional_price (k n) left (ν n) (μ n)).trans
  apply measureReal_mono (μ:=θ.prod (P n)) (h₂:=measure_ne_top _ _) 
  intro y h
  exact ⟨h.1,not_le.mpr h.2⟩

end GTAll.ERCenter
