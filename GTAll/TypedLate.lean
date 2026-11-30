import GTAll.WeightedTwo
import GTAll.TypedShortfall

namespace GTAll.TypedMargin
open Filter Set Finset GTAll.Rows GTAll.Prescribed GTAll.ERCenter GTAll.ERFixedMargin
set_option autoImplicit false
variable {V : Type*} [Fintype V] [Nonempty V]

/-- Eventual small size-bias error under the original degree envelope, with
    the population and the threshold-two atoms permitted to vary. -/
theorem size_bias_small (C δ : ℝ) (p : 0<δ) :
    ∀ᶠ d : ℝ in atTop,0<d ∧ C*Real.sqrt d/d≤δ := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((C/δ)^2)] with d d1 big
  have dp : 0<d := by linarith
  have sq := Real.sq_sqrt dp.le
  have r : C/δ≤Real.sqrt d := le_of_sq_le_sq (by rw [sq]; exact big) (Real.sqrt_nonneg _)
  have t := mul_le_mul_of_nonneg_right ((div_le_iff₀ p).mp r) (Real.sqrt_nonneg d)
  refine ⟨dp,(div_le_iff₀ dp).mpr ?_⟩
  nlinarith only [t,congrArg (fun x : ℝ => δ*x) sq]

theorem late_margin (q β ε C : ℝ) (b0 : 0<β) (bq : β<q) (ep : 0<ε) :
    ∃ f : ℝ,0<f ∧ ∀ᶠ d : ℝ in atTop,∀ (n : ℕ) (_ : 0<n) (degree : Fin n → ℕ),
    (∀ i,|(degree i:ℝ)-d|≤C*Real.sqrt d) → ∀ (g : Fin n → ℕ → ℝ) (q₂ : Fin n → ℝ),
    (∀ i j,0≤g i j) → (∀ i,q₂ i∈Set.Icc 0 1) → (∀ i j,j≥2 → q₂ i≤g i j) → q≤mean q₂ →
      ∀ z∈Set.Icc (ε/d) β, z≤1 → f≤typedResponse degree d g z-z := by
  let q' := (q+β)/2
  have lower : β<q' := by dsimp [q']; linarith
  have qp := b0.trans lower
  obtain ⟨K,kp,bound⟩ := choose_late_mean lower qp
  let h := q'*(ε/4/(3+ε/4))^2
  have hp : 0<h := by dsimp [h]; positivity
  let f := min (h/2) ((q'-β)/2)
  refine ⟨f,lt_min (half_pos hp) (half_pos (sub_pos.mpr lower)),?_⟩
  filter_upwards [GTAll.Endpoints.degree_band C,size_bias_small C ((q-β)/2) (half_pos (sub_pos.mpr bq)),
    eventually_ge_atTop (12:ℝ),inverse_small (4*K) 1 (by decide) (h/2) (half_pos hp)] with d degreeLim bias d12 klim
  intro n hn degree envelope g q₂ positive inRange mass avg z hz z1
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have dp := bias.1
  have zp : 0<z := (div_pos ep dp).trans_le hz.1
  have weightGap := weight_error degree dp envelope q₂ (fun i => (inRange i).1) (fun i => (inRange i).2)
  have wq : q'≤∑ i,weight degree d i*q₂ i := by
    dsimp only [q']; linarith only [(abs_le.mp weightGap).1,bias.2,avg]
  have lowerDegree (i : Fin n) : d/4≤(degree i-1:ℕ) := by
    obtain ⟨lo,_⟩ := degreeLim.2 (degree i) (envelope i)
    have pos : 1≤degree i := by exact_mod_cast (show (1:ℝ)≤degree i by linarith)
    rw [Nat.cast_sub pos,Nat.cast_one]; linarith
  have two (i : Fin n) : 2≤degree i-1 := by exact_mod_cast (show (2:ℝ)≤(degree i-1:ℕ) by linarith [lowerDegree i])
  have estimate {x : ℝ} (xp : 0≤x) (small : x≤d/4*z) : q'*(x/(3+x))^2≤typedResponse degree d g z := by
    apply (mul_le_mul_of_nonneg_right wq (sq_nonneg _)).trans
    exact weighted_two degree dp g q₂ positive (fun i => (inRange i).1) mass ⟨zp.le,z1⟩ xp two
      (fun i => small.trans (mul_le_mul_of_nonneg_right (lowerDegree i) zp.le))
  by_cases low : z≤4*K/d
  · have hlow := estimate (x:=ε/4) (by positivity) (by nlinarith only [(div_le_iff₀ dp).mp hz.1])
    change h≤_ at hlow
    have small : z≤h/2 := low.trans (by simpa using klim.le)
    exact (min_le_left _ _).trans (by linarith)
  · have hhigh := estimate kp.le (by nlinarith only [(div_le_iff₀ dp).mp (lt_of_not_ge low).le])
    exact (min_le_right _ _).trans (by linarith only [hhigh,bound,hz.2])

end GTAll.TypedMargin
