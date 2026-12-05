import GTAll.FirstHitIndependentRows
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
namespace GTAll.Clocks
open MeasureTheory Set Finset Filter Real
open Classical

/-- The optional squared-increment sum of a one-jump count minus a Lipschitz
continuous compensator, with deterministic mesh error valid on every sample. -/
theorem one_jump_quadratic_partition (N : ℕ) (I A : ℕ → ℝ) {h : ℝ} (_hn : 0≤h)
    (counts : ∀ i<N,I (i+1)-I i=0 ∨ I (i+1)-I i=1)
    (exposures : ∀ i<N,0≤A (i+1)-A i ∧ A (i+1)-A i≤h) :
    |(∑ i∈range N,((I (i+1)-A (i+1))-(I i-A i))^2)-(I N-I 0)|≤
      h*((A N-A 0)+2*(I N-I 0)) := by
  have each (i) (hi : i<N) :
      |((I (i+1)-A (i+1))-(I i-A i))^2-(I (i+1)-I i)|≤
        h*((A (i+1)-A i)+2*(I (i+1)-I i)) := by
    let a := A (i+1)-A i
    have ⟨an,ab⟩ := exposures i hi
    rcases counts i hi with zero|one
    · rw [show I (i+1)-A (i+1)-(I i-A i)= -a by dsimp [a];linarith only [zero],zero]
      simp only [neg_sq,sub_zero,abs_of_nonneg (sq_nonneg a),mul_zero,add_zero]
      simpa only [sq] using mul_le_mul_of_nonneg_right ab an
    · rw [show I (i+1)-A (i+1)-(I i-A i)=1-a by dsimp [a];linarith only [one],one]
      apply abs_le.mpr
      have upper : a*a≤h*a := mul_le_mul_of_nonneg_right ab an
      constructor <;> dsimp only [a] at * <;> nlinarith only [upper,sq_nonneg (A (i+1)-A i),an,ab,_hn,mul_nonneg _hn an]
  rw [←Finset.sum_range_sub I N,←Finset.sum_sub_distrib]
  calc _ ≤ ∑ i∈range N,|((I (i+1)-A (i+1))-(I i-A i))^2-(I (i+1)-I i)| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ i∈range N,h*((A (i+1)-A i)+2*(I (i+1)-I i)) := sum_le_sum fun i hi => each i (mem_range.mp hi)
       _ = _ := by rw [←mul_sum,sum_add_distrib,←mul_sum,Finset.sum_range_sub A N]

theorem square_increment_set_expectation {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Filtration NNReal m) (X : NNReal → Ω → ℝ) (mart : Martingale X f P)
    (squareInt : ∀ t u,Integrable (X t*X u) P)
    {s t : NNReal} (st : s≤t) (E : Set Ω) (he : MeasurableSet[f s] E) :
    (∫ w in E,(X t w-X s w)^2 ∂P)=(∫ w in E,(X t w)^2 ∂P)-(∫ w in E,(X s w)^2 ∂P) := by
  have cross : (∫ w in E,(X s*X t) w ∂P)=∫ w in E,(X s*X s) w ∂P := by
    rw [←setIntegral_condExp (f.le s) (squareInt s t) he]
    apply integral_congr_ae
    apply ae_restrict_of_ae
    exact (condExp_mul_of_stronglyMeasurable_left (mart.adapted s) (squareInt s t) (mart.integrable t)).trans
      (EventuallyEq.rfl.mul (mart.2 s t st))
  have repr : (fun w => (X t w-X s w)^2)=fun w => (X t*X t) w-2*(X s*X t) w+(X s*X s) w := by
    funext w;simp only [Pi.mul_apply];ring
  rw [repr]
  have intsub : Integrable (fun w => (X t*X t) w-2*(X s*X t) w) P := (squareInt t t).sub ((squareInt s t).const_mul 2)
  rw [integral_add intsub.integrableOn (squareInt s s).integrableOn,
    integral_sub (squareInt t t).integrableOn ((squareInt s t).const_mul 2).integrableOn,integral_const_mul,cross]
  simp only [sq,Pi.mul_apply];ring

theorem martingale_partition_quadratic_mean {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Filtration NNReal m) (X : NNReal → Ω → ℝ) (mart : Martingale X f P) (squareInt : ∀ t u,Integrable (X t*X u) P)
    (N : ℕ) (u : ℕ → NNReal) (mono : Monotone u) (E : Set Ω) (he : MeasurableSet[f (u 0)] E) :
    (∫ w in E,∑ i∈range N,(X (u (i+1)) w-X (u i) w)^2 ∂P)=
      (∫ w in E,(X (u N) w)^2 ∂P)-(∫ w in E,(X (u 0) w)^2 ∂P) := by
  have integ (i) : Integrable (fun w => (X (u (i+1)) w-X (u i) w)^2) P := by
    let s := u i
    let t := u (i+1)
    have repr : (fun w => (X t w-X s w)^2)=fun w => (X t*X t) w-2*(X s*X t) w+(X s*X s) w := by
      funext w;simp only [Pi.mul_apply];ring
    rw [show (fun w => (X (u (i+1)) w-X (u i) w)^2)=(fun w => (X t w-X s w)^2) from rfl,repr]
    exact ((squareInt t t).sub ((squareInt s t).const_mul 2)).add (squareInt s s)
  rw [integral_finset_sum _ (fun i _ => (integ i).integrableOn)]
  calc _ = ∑ i∈range N,((∫ w in E,(X (u (i+1)) w)^2 ∂P)-(∫ w in E,(X (u i) w)^2 ∂P)) :=
        sum_congr rfl (fun i _ => square_increment_set_expectation P f X mart squareInt (mono (Nat.le_succ i)) E ((f.mono (mono (Nat.zero_le i))) _ he))
       _ = _ := Finset.sum_range_sub (fun i => ∫ w in E,(X (u i) w)^2 ∂P) N
end GTAll.Clocks
