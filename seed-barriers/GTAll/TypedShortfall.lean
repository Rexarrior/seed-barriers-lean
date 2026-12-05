import GTAll.TwoMarkTail
import GTAll.ClockEndpoints

namespace GTAll.Endpoints

open MeasureTheory Finset Filter GTAll.Marks
set_option autoImplicit false

/-- Terminal threshold-two mean under heterogeneous thresholds. Each vertex
    has its own actual atom and prescribed degree. -/
theorem typed_shortfall {V : Type*} [Fintype V] [Nonempty V] {β d : ℝ}
    (bp : 0<β) (b1 : β≤1) (large : 4≤d) (degree : V → ℕ)
    (lo : ∀ v,d/2≤degree v) (hi : ∀ v,(degree v:ℝ)≤2*d)
    (ν : V → Measure ℕ) [∀ v,IsProbabilityMeasure (ν v)] (μ : Measure Bool) [IsProbabilityMeasure μ]
    (p : μ.real {true}=β) :
    let B := fun v => binomLaw (Fin (degree v)) μ
    (∑ v,(ν v).real {2})/(Fintype.card V:ℝ)-2*(1+d)*Real.exp (-(β/4*d))≤
      (∑ v,(ν v).real {2}*(B v).real (Set.Ici 2))/(Fintype.card V:ℝ) := by
  let B := fun v => binomLaw (Fin (degree v)) μ
  let e := 2*(1+d)*Real.exp (-(β/4*d))
  have ep : 0≤e := by dsimp [e]; positivity
  haveI (v : V) : IsProbabilityMeasure (B v) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have each (v : V) : (ν v).real {2}-e≤(ν v).real {2}*(B v).real (Set.Ici 2) := by
    have comp : Set.Ici 2=({k : ℕ | k<2})ᶜ := by ext k; simp
    rw [comp,measureReal_compl MeasurableSet.of_discrete,measureReal_univ_eq_one]
    have a : (ν v).real {2}≤1 := (measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one
    have b := degree_fewer_two bp b1 large (degree v) (lo v) (hi v) μ p
    change (B v).real {k | k<2}≤e at b
    nlinarith only [mul_le_mul a b measureReal_nonneg zero_le_one]
  have h := sum_le_sum (s:=univ) (fun v _ => each v)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at h
  have Np : 0<(Fintype.card V:ℝ) := by positivity
  apply (le_div_iff₀ Np).mpr
  change ((∑ v,(ν v).real {2})/(Fintype.card V:ℝ)-e)*(Fintype.card V:ℝ)≤_
  convert h using 1; field_simp

/-- The two-sided degree bounds needed above follow uniformly from the
    manuscript's O(sqrt d) control with a fixed constant. -/
theorem degree_band (C : ℝ) :
    ∀ᶠ d : ℝ in atTop,4≤d ∧ ∀ k : ℕ, |(k:ℝ)-d|≤C*Real.sqrt d → d/2≤k ∧ (k:ℝ)≤2*d := by
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (4*C^2)] with d d4 huge
  refine ⟨d4,?_⟩
  intro k diff
  have dp : 0≤d := by linarith
  have sq := Real.sq_sqrt dp
  have h : C*Real.sqrt d≤d/2 := by
    have a := mul_le_mul_of_nonneg_right huge dp
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq]
    nlinarith only [a]
  constructor <;> linarith [(abs_le.mp diff).1,(abs_le.mp diff).2]

theorem typed_shortfall_eventually (C : ℝ) {β : ℝ} (bp : 0<β) (b1 : β≤1) :
    ∀ᶠ d : ℝ in atTop,∀ (n : ℕ) (_ : 0<n) (degree : Fin n → ℕ),
      (∀ v,|(degree v:ℝ)-d|≤C*Real.sqrt d) →
      ∀ (ν : Fin n → Measure ℕ) [∀ v,IsProbabilityMeasure (ν v)]
      (μ : Measure Bool) [IsProbabilityMeasure μ],μ.real {true}=β →
      (∑ v,(ν v).real {2})/(n:ℝ)-2*(1+d)*Real.exp (-(β/4*d))≤
        (∑ v,(ν v).real {2}*(binomLaw (Fin (degree v)) μ).real (Set.Ici 2))/(n:ℝ) := by
  filter_upwards [degree_band C] with d bands
  intro n hn degree envelope ν _ μ _ p
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h (v : Fin n) := bands.2 (degree v) (envelope v)
  simpa only [Fintype.card_fin] using typed_shortfall bp b1 bands.1 degree (fun v => (h v).1) (fun v => (h v).2) ν μ p

end GTAll.Endpoints
