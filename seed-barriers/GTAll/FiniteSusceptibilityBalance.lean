import GTAll.OrdinaryGraphTime
import GTAll.PathCopies

namespace GTAll.Quenched
open MeasureTheory

/-- Moment consequence of the exact first-passage balance. In the
    application the physical queue establishes each displayed payment
    separately. This auxiliary lemma never assumes a susceptibility
    bound or a bound on the second moment of the stopping time. -/
theorem finite_susceptibility_balance {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (T Z U : Ω → ℝ) {m p : ℝ}
    (mp : 0≤m) (pp : 0≤p) (_p1 : p≤1) (subcrit : m*p<1)
    (size : ∀ x,0≤T x) (waste : ∀ x,0≤U x)
    (balance : ∀ x,(1-m*p)*T x=1+Z x-U x)
    (mart : (∫ x,Z x ∂P)=0)
    (quad : (∫ x,(Z x)^2 ∂P)=m*p*(1-p)*(∫ x,T x ∂P))
    (overpay : (∫ x,U x ∂P)≤p*(∫ x,(T x)^2 ∂P)) :
    let δ := 1-m*p
    let t := ∫ x,T x ∂P
    0≤1/δ-t ∧ 1/δ-t≤2*p/δ^4 ∧ (∫ x,(T x)^2 ∂P)≤2/δ^3 := by
  let δ := 1-m*p
  let t := ∫ x,T x ∂P
  let s := ∫ x,(T x)^2 ∂P
  let u := ∫ x,U x ∂P
  have pos : 0<δ := sub_pos.mpr subcrit
  have upper : δ≤1 := sub_le_self _ (mul_nonneg mp pp)
  have nonneg : 0≤u := integral_nonneg waste
  have nn : 0≤t := integral_nonneg size
  have first : δ*t=1-u := by
    have eq := integral_congr_ae (μ:=P) (Filter.Eventually.of_forall balance)
    rw [integral_const_mul,integral_sub Integrable.of_finite Integrable.of_finite,
      integral_add (integrable_const _) Integrable.of_finite,mart,integral_const] at eq
    simpa [δ,t,u] using eq
  have tbound : t≤1/δ := (le_div_iff₀ pos).mpr (by linarith)
  have point (x) : δ^2*(T x)^2≤1+2*Z x+(Z x)^2 := by
    have lo := mul_nonneg pos.le (size x)
    have hi : δ*T x≤1+Z x := by dsimp [δ]; linarith [balance x,waste x]
    have bd := pow_le_pow_left₀ lo hi 2
    nlinarith only [bd]
  have second : δ^2*s≤1+m*p*(1-p)*t := by
    have pay := integral_mono (μ:=P) Integrable.of_finite Integrable.of_finite point
    rw [integral_const_mul,integral_add Integrable.of_finite Integrable.of_finite,
      integral_add (integrable_const _) Integrable.of_finite,integral_const_mul,mart,integral_const,quad] at pay
    simpa [s,t] using pay
  have var : m*p*(1-p)≤1 := (mul_le_of_le_one_right (mul_nonneg mp pp) (sub_le_self 1 pp)).trans subcrit.le
  have budget : δ^2*s≤1+1/δ := second.trans (add_le_add_left
    ((mul_le_mul_of_nonneg_right var nn).trans (by simpa using tbound)) _)
  have sp : s≤2/δ^3 := by
    apply (le_div_iff₀ (pow_pos pos 3)).mpr
    have x := mul_le_mul_of_nonneg_left budget pos.le
    have inv : δ*(1/δ)=1 := by field_simp
    rw [mul_add,mul_one,inv] at x
    calc
      _ = δ*(δ^2*s) := by ring
      _ ≤ δ+1 := x
      _ ≤ 2 := by linarith only [upper]
  have gap : (1/δ-t)*δ=u := by field_simp [pos.ne']; linarith only [first]
  have err : 1/δ-t≤2*p/δ^4 := by
    have safe := overpay.trans (mul_le_mul_of_nonneg_left sp pp)
    change u≤p*(2/δ^3) at safe
    apply (le_div_iff₀ (pow_pos pos 4)).mpr
    have paid := mul_le_mul_of_nonneg_right safe (pow_nonneg pos.le 3)
    have cancel : p*(2/δ^3)*δ^3=2*p := by field_simp; ring
    rw [←gap,cancel] at paid
    nlinarith only [paid]
  exact ⟨sub_nonneg.mpr tbound,err,sp⟩

end GTAll.Quenched
