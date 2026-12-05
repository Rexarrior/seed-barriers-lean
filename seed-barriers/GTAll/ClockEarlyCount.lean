import GTAll.RareIndicatorCount
import GTAll.ERBudget
import GTAll.TypedCoefficients

namespace GTAll.Endpoints
open Finset MeasureTheory GTAll.Clocks GTAll.HitTimes GTAll.ERCenter
set_option autoImplicit false
variable {V : Type*} [Fintype V]

/-- A rare-event endpoint on the original heterogeneous clock rows. The
    threshold-one atom has no extra size bias in the number of vertices. -/
theorem clock_early_count (deg : V → ℕ) (ν : V → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    {d u L C : ℝ} (hd : 1≤d) (hu : 0≤u) (cc : 0≤C)
    (early : hitProb u≤L/d^3) (cap : ∀ i,(deg i:ℝ)≤2*d)
    (zero : ∀ i,(ν i).real {0}=0) (one : ∀ i,(ν i).real {1}≤C/d) :
    let e := (Fintype.card V:ℝ)/d^3
    let K := 2*C*L+2*L^2
    let f := fun i (w : (Fin (deg i) → ℝ) × ℕ) => decide (w.2≤ringCount u w.1)
    (Measure.pi (fun i => clockRowLaw (deg i) (ν i))).real
      {w | ((Real.exp 1-1)*K+1)*e≤countTrue f w}≤Real.exp (-e) := by
  let μ := lifetime.map (expired u)
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_map (expired_measurable u).aemeasurable
  haveI (i : V) : IsProbabilityMeasure (marksLaw (deg i) u) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  let z := hitProb u
  let K := 2*C*L+2*L^2
  let f := fun i (w : (Fin (deg i) → ℝ) × ℕ) => decide (w.2≤ringCount u w.1)
  let P := fun i => clockRowLaw (deg i) (ν i)
  have dp : 0<d := by linarith
  have zp : 0≤z := by dsimp [z,hitProb]; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)]
  have mass (i) : (P i).real {w | f i w=true}=erParameter (ν i) μ (deg i) := by
    let H := fun w : (Fin (deg i) → ℝ) × ℕ => (w.2,ringCount u w.1)
    have m : MeasurePreserving (ringCount (j:=deg i) u) _ (marksLaw (deg i) u) := ⟨measurable_ring _ _,count_distribution _ _⟩
    have law : MeasurePreserving H (P i) ((ν i).prod (marksLaw (deg i) u)) :=
      (Measure.measurePreserving_swap).comp (m.prod (MeasurePreserving.id (ν i)))
    have ev : {w | f i w=true}=H ⁻¹' {x : ℕ × ℕ | x.1≤x.2} := by ext w; simp [f,H]
    rw [ev]; exact congrArg ENNReal.toReal (law.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet)
  have each (i) : (P i).real {w | f i w=true}≤K/d^3 := by
    rw [mass]
    have atoms := GTAll.TypedMargin.atom_data (ν i) (zero i)
    have est := parameter_envelope (deg i) (ν i) μ atoms.1
    dsimp only at est; rw [atoms.2.1,show μ.real {true}=z from expired_parameter hu] at est
    have product := mul_le_mul (cap i) early zp (by positivity)
    have lin := mul_le_mul (one i) product (mul_nonneg (Nat.cast_nonneg _) zp) (div_nonneg cc dp.le)
    have sq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) zp) product 2
    have norm : C/d*(2*d*(L/d^3))+(2*d*(L/d^3))^2/2=(2*C*L)/d^3+2*L^2/d^4 := by field_simp; ring
    have t := div_le_div_of_nonneg_left (by positivity : 0≤2*L^2) (pow_pos dp 3)
      (pow_le_pow_right₀ hd (by decide : 3≤4))
    dsimp [K]; apply est.trans; linarith only [lin,sq,norm,t,show (2*C*L+2*L^2)/d^3=(2*C*L)/d^3+2*L^2/d^3 by ring]
  have tot : expectedCount P f≤K*((Fintype.card V:ℝ)/d^3) := by
    apply (sum_le_sum (s:=univ) (fun i _ => each i)).trans_eq
    simp only [sum_const,card_univ,nsmul_eq_mul]; ring
  have mf (i) : Measurable (f i) := by
    exact (measurable_of_countable (fun w : ℕ × ℕ => decide (w.2≤w.1))).comp (((measurable_ring _ _).comp measurable_fst).prodMk measurable_snd)
  dsimp only
  apply (rare_rows P f mf _).trans (Real.exp_le_exp.mpr ?_)
  have pos : 0≤Real.exp 1-1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  nlinarith only [mul_le_mul_of_nonneg_left tot pos]
end GTAll.Endpoints
