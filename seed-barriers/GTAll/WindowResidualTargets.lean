import GTAll.WindowResidualConditional

namespace GTAll.ERCenter
open MeasureTheory GTAll.Rows GTAll.Marks GTAll.Clocks Real
local instance residualTargetSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance residualTargetDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- On the original labelled graph the conditional error for *any* higher
target up to the residual threshold is bounded by the same exponential
price. At the full target there is also the separate linear price. -/
theorem original_residual_target_prices {n : ℕ} (np : 0<n) (k : Fin (n+1)) (κ : ℝ)
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    let η := (ν.prod (binomLaw (Fin ⌊κ*n⌋₊) μ)).real {z | z.2<z.1}
    let h := ⌈κ*n⌉₊
    let q (u : ℕ) (z : (Fin n → ℕ) × (Address n (Fin n) → Bool)) := conditionalTerminal k u (graph z.2) z.1
    (∀ l : ℕ,h≤l → l≤⌈(n:ℝ)-n*η-(n:ℝ)^(2/3:ℝ)⌉₊ →
      (∫ z,(q h z-q l z)^2 ∂P)≤exp (-2*(n:ℝ)^(1/3:ℝ))) ∧
    (h≤n → (∫ z,(q h z-q n z)^2 ∂P)≤((n:ℝ)-k.val)*η) := by
  intro P η h q
  have bounds := original_window_residual np k κ ν μ
  constructor
  · intro l hl cap
    apply (original_residual_conditional_price k hl ν μ).trans
    apply (measureReal_mono ?_).trans bounds.1
    rintro ⟨S,r,G⟩ ⟨reach,small⟩
    let T := (closure (graph G) r S).card
    have le : T≤n := by simpa only [Fintype.card_fin] using (closure (graph G) r S).card_le_univ
    have cut : (T:ℝ)<(n:ℝ)-n*η-(n:ℝ)^(2/3:ℝ) := Nat.lt_ceil.mp (lt_of_lt_of_le small cap)
    refine ⟨reach,?_⟩
    change (n:ℝ)*η+(n:ℝ)^(2/3:ℝ)<((n-T:ℕ):ℝ)
    rw [Nat.cast_sub le]
    linarith only [cut]
  · intro hn
    exact (original_residual_conditional_price k hn ν μ).trans bounds.2

end GTAll.ERCenter
