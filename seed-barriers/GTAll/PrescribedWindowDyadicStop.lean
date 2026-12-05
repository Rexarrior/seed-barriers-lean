import GTAll.PrescribedWindowStopInterval
import GTAll.PrescribedWindowSeedClassProfile
import GTAll.PrescribedWindowTrueClockDrift

namespace GTAll.ClockMargins
open MeasureTheory Set Finset Real GTAll.Clocks GTAll.ClockQueue GTAll.Pairing GTAll.Prescribed
local instance dyadicSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance dyadicSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Four terms of the dyadic price, with a constant only depending on
the horizon and drift margin. This algebra uses the actual stopped-queue
normalization and the degree-class cost of the uniform seed sample. -/
theorem dyadic_error_rescaling {n d K h c C s r a : ℝ} (np : 0<n) (dp : 0<d) (kp : 0<K)
    (hp : 0<h) (cp : 0<c) (cn : 0≤C) (rn : 0≤r) (an : 0≤a) (sp : 0<s)
    (sq : s^2=d^2*n*h) :
    let e := c*n*d*K*h^2/(3*s)
    C*(n*d*(2*h)+1)/(e*s)^2 + 32768/e^2 +
        (32768*(d⁻¹+32*d^2*h)/(e/2)^2+(2*d)^2*r*a/(e/2*s)^2) ≤
      (9/c^2)*(2*C+4358160)*
        ((1+d⁻¹)/(n*K^2*h^3)+d^2/(n*K^2*h^2)+r*a/(n^2*K^2*h^4)+1/(n^2*d^2*K^2*h^4)) := by
  intro e
  let M := c*n*d*K*h^2
  have mp : 0<M := by dsimp [M]; positivity
  have es : e*s=M/3 := by dsimp [e,M]; field_simp; ring
  have hs : e/2*s=M/6 := by linarith only [es]
  have e2 : e^2=M^2/(9*s^2) := by dsimp [e,M]; field_simp [sp.ne']; ring
  have eh : (e/2)^2=M^2/(36*s^2) := by rw [div_pow,e2]; field_simp [sp.ne']; ring
  let u := 1/(n*K^2*h^3)
  let v := d^2/(n*K^2*h^2)
  let t := r*a/(n^2*K^2*h^4)
  let z := 1/(n^2*d^2*K^2*h^4)
  let A := 2*C+4358160
  have exactPrice :
      C*(n*d*(2*h)+1)/(e*s)^2+32768/e^2+
      (32768*(d⁻¹+32*d^2*h)/(e/2)^2+(2*d)^2*r*a/(e/2*s)^2) =
      (9/c^2)*(32768*u+(2*C+131072)*(d⁻¹*u)+4194304*v+16*t+C*z) := by
    rw [es,hs,e2,eh,sq]
    dsimp only [u,v,t,z,M]
    field_simp [np.ne',dp.ne',kp.ne',hp.ne',cp.ne']; ring
  rw [exactPrice,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change _≤A*((1+d⁻¹)/(n*K^2*h^3)+v+t+z)
  rw [show (1+d⁻¹)/(n*K^2*h^3)=u+d⁻¹*u by dsimp [u]; ring]
  have up : 0≤u := by dsimp [u]; positivity
  have vp : 0≤v := by dsimp [v]; positivity
  have tp : 0≤t := by dsimp [t]; positivity
  have zp : 0≤z := by dsimp [z]; positivity
  have du : 0≤d⁻¹*u := mul_nonneg (inv_nonneg.mpr dp.le) up
  calc _ ≤ A*u+A*(d⁻¹*u)+A*v+A*t+A*z := by
             gcongr <;> dsimp [A] <;> linarith only [cn]
       _ = _ := by ring

/-- The actual stop in a truncated dyadic interval satisfies (pw-dyadic),
also at either endpoint. The hypotheses retain the manuscript's applicable
time range and lower drift margin. -/
theorem original_dyadic_stop_price {n k : ℕ} [Nonempty (Fin (endCount k))] (j : Fin n → ℕ)
    (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (zero : ν.real {0}=0) (a : ℕ) (ha : a≤Fintype.card (Fin n)) (ap : 0<a) (jp : ∀ i,0<j i)
    {h r U d K c : ℝ} (np : 0<n) (dp : 0<d) (kp : 0<K) (cp : 0<c) (hp : 0<h)
    (early : 16*h≤1/2) (cap : ∀ i,(j i:ℝ)≤2*d) (avg : mean (fun i => (j i:ℝ))=d)
    (thin : ν.real {1}*d≤1) (lr : h≤r) (rr : r≤2*h) (ru : r≤U)
    (margin : ∀ u∈Icc h r,c*n*d*K*u^2≤testDrift (k:=k) j (fun _ => ν) a u) :
    let P := inputLaw j (fun _ => ν) a ha
    let C := 2*exponentialSquarePrice*(16*exp (4*U))^2
    P.real {s | stopped idx s∈Icc h r} ≤
      (9/c^2)*(2*C+4358160)*((1+d⁻¹)/(n*K^2*h^3)+d^2/(n*K^2*h^2)+
        (Finset.univ.image j).card*a/((n:ℝ)^2*K^2*h^4)+1/((n:ℝ)^2*d^2*K^2*h^4)) := by
  intro P C
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  let s := d*sqrt (n*h)
  let e := c*n*d*K*h^2/(3*s)
  have sp : 0<s := mul_pos dp (sqrt_pos.mpr (mul_pos nr hp))
  have ep : 0<e := by dsimp [e]; positivity
  have close := clock_inverse (by positivity : 0≤16*h) early (by norm_num : (1/2:ℝ)<1)
  have enc : r≤clockTime (16*h) := by
    have env := Real.add_one_le_exp (-clockTime (16*h))
    have id := close.2.1
    unfold hitProb at id
    linarith only [env,id,hp,rr]
  have e0 : 0≤exponentialSquarePrice := by
    unfold exponentialSquarePrice
    have nn := tsum_nonneg (fun j : ℕ => show 0≤((j:ℝ)^2+1)*Real.exp (-1)^j by positivity)
    linarith
  have cn : 0≤C := by dsimp [C]; positivity
  have ends := (prescribed_original_clock_drift np j idx dp avg ν a (le_refl (0:ℝ))).1
  have sq : s^2=d^2*n*h := by dsimp [s]; rw [mul_pow,sq_sqrt (mul_nonneg nr.le hp.le)]; ring
  have cost := stop_interval_price j idx ν zero a ha ap jp np dp hp early cap thin hp.le (hp.le.trans lr) ru enc ep
  have price := cost (fun u hu => show 3*e*s≤_ by
    rw [show 3*e*s=c*n*d*K*h^2 by dsimp [e]; field_simp; ring]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hu.1 2) (by positivity)).trans (margin u hu))
  have seed := physical_seed_class_maximum j ν a ha cap close.1
  have numer : C*((endCount k:ℝ)*r+1)≤C*((n:ℝ)*d*(2*h)+1) := by
    rw [ends]
    gcongr
  apply price.trans
  apply le_trans _ (dyadic_error_rescaling nr dp kp hp cp cn (Nat.cast_nonneg (Finset.univ.image j).card)
    (Nat.cast_nonneg a) sp sq)
  change C*((endCount k:ℝ)*r+1)/(e*s)^2+32768/e^2+
    (32768*(d⁻¹+32*d^2*h)/(e/2)^2+gaussianSeedMaximumMoment j ν a ha (clockTime (16*h))/(e/2*s)^2)≤_
  gcongr
  exact seed
end GTAll.ClockMargins
