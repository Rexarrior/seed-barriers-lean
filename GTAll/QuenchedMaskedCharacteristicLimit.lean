import GTAll.ReferenceCharacteristicMeanSquare
namespace GTAll.Quenched
open Filter Topology MeasureTheory ProbabilityTheory Set

/-- Masking a bounded conditional characteristic mean costs at most
eight times the actual mean probability of rejection in squared distance,
plus twice the corresponding unmasked reference error. -/
theorem masked_reference_characteristic_l2 {E : ℕ → Type*} [∀ n,Countable (E n)]
    [∀ n,MeasurableSpace (E n)] [∀ n,MeasurableSingletonClass (E n)]
    (P : ∀ n,Measure (E n)) [∀ n,IsProbabilityMeasure (P n)]
    (law : (Σ n,E n) → ProbabilityMeasure ℝ) (normal : ProbabilityMeasure ℝ)
    (lim : Tendsto law (environmentFilter P) (𝓝 normal)) (t : ℝ)
    (m : (Σ n,E n) → ℂ) (u : (Σ n,E n) → ℝ) (ur : ∀ i,u i∈Icc 0 1)
    (b : ∀ i,‖m i-charFun (law i : Measure ℝ) t‖≤2*u i)
    (loss : Tendsto (fun n => ∫ e,u ⟨n,e⟩ ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ e,‖m ⟨n,e⟩-charFun (normal : Measure ℝ) t‖^2 ∂P n) atTop (𝓝 0) := by
  let γ := charFun (normal : Measure ℝ) t
  let χ (i : Σ n,E n) := charFun (law i : Measure ℝ) t
  have raw := conditional_reference_characteristic_l2 P law normal lim t
  have int {n : ℕ} (F : E n → ℝ) (K : ℝ) (pos : ∀ e,0≤F e) (bound : ∀ e,F e≤K) :
      Integrable F (P n) := (integrable_const K).mono' (measurable_of_countable F).aestronglyMeasurable
        (.of_forall (fun e => (Real.norm_of_nonneg (pos e)).le.trans (bound e)))
  have distBound (i) : ‖χ i-γ‖≤2 := (norm_sub_le ..).trans
    (by dsimp only [χ,γ]; linarith only [norm_charFun_le_one (μ:=(law i : Measure ℝ)) t,norm_charFun_le_one (μ:=(normal : Measure ℝ)) t])
  have price (i) : ‖m i-γ‖^2≤8*u i+2*‖χ i-γ‖^2 := by
    have tri : ‖m i-γ‖≤2*u i+‖χ i-γ‖ := by
      rw [show m i-γ=(m i-χ i)+(χ i-γ) by abel]
      exact (norm_add_le ..).trans (add_le_add_right (b i) _)
    have sq := pow_le_pow_left₀ (norm_nonneg _) tri 2
    nlinarith only [sq,sq_nonneg (2*u i-‖χ i-γ‖),mul_nonneg (ur i).1 (sub_nonneg.mpr (ur i).2)]
  have upper := (loss.const_mul 8).add (raw.const_mul 2)
  simp only [mul_zero,add_zero] at upper
  apply squeeze_zero' (.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _)) _ upper
  apply Eventually.of_forall
  intro n
  have ui := int (n:=n) (fun e => u ⟨n,e⟩) 1 (fun e => (ur _).1) (fun e => (ur _).2)
  have ri := int (n:=n) (fun e => ‖χ ⟨n,e⟩-γ‖^2) 4 (fun _ => sq_nonneg _) (fun e =>
    (pow_le_pow_left₀ (norm_nonneg _) (distBound ⟨n,e⟩) 2).trans_eq (by norm_num))
  have ub (e : E n) : 8*u ⟨n,e⟩+2*‖χ ⟨n,e⟩-γ‖^2≤16 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (distBound ⟨n,e⟩) 2
    linarith only [h,(ur ⟨n,e⟩).2]
  have mi := int (n:=n) (fun e => ‖m ⟨n,e⟩-γ‖^2) 16 (fun _ => sq_nonneg _) (fun e => (price _).trans (ub e))
  have integrated := integral_mono mi ((ui.const_mul 8).add (ri.const_mul 2)) (fun e => price ⟨n,e⟩)
  change (∫ e,‖m ⟨n,e⟩-γ‖^2 ∂P n)≤∫ e,8*u ⟨n,e⟩+2*‖χ ⟨n,e⟩-γ‖^2 ∂P n at integrated
  rw [integral_add (ui.const_mul 8) (ri.const_mul 2),integral_const_mul,integral_const_mul] at integrated
  exact integrated
end GTAll.Quenched
