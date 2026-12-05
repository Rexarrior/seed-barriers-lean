import GTAll.FirstHitJointApproximation
import GTAll.PrescribedBrownianUnits
namespace GTAll.Clocks
open MeasureTheory GTAll.Prescribed Set Finset Real
open Classical

theorem first_hit_brownian_compact_error {n : ℕ} (np : 0<n) (j : Fin n → ℕ) (seed : Finset (Fin n))
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {d K c : ℝ} (dp : 0<d) (kp : 0<K) (cn : 0≤c)
    (atom : ν.real {1}=(1-c/d)/d) (cap : ∀ i,(j i:ℝ)≤2*d) (R : NNReal) :
    let a := brownianSeedUnit n K
    let u := brownianClockUnit n K
    let G := d*a
    let T := Finset.univ \ seed
    let q := ν.real {1}
    let P := Measure.pi fun i => clockRowLaw (j i) ν
    ∃ H : (∀ i,(Fin (j i) → ℝ) × ℕ) → ℝ, Measurable H ∧ Integrable H P ∧
      (∀ w,∀ s : NNReal,s≤R →
        |(∑ i∈T,(j i:ℝ)*(rowHitCount (j i) (u*s) (w i)-firstRowExposure (j i) q (u*s) (w i)))/G-
          (∑ i∈T,(j i:ℝ)*(rowHitCount (j i) (u*s) (w i)-firstHitCDF (j i) q (u*s)))/G|≤H w) ∧
      (∫ w,H w ∂P)≤16*(R:ℝ)^2/K := by
  intro a u G T q P
  obtain ⟨ap,up,_,_,scale,_,_⟩ := brownian_units (show 0<(n:ℝ) by exact_mod_cast np) kp
  change (n:ℝ)*K*u^2=a at scale
  have gp : 0<G := mul_pos dp ap
  let r : NNReal := ⟨u*R,mul_nonneg up.le R.coe_nonneg⟩
  obtain ⟨H,hm,hi,uniform,mean⟩ := original_first_hit_uniform_approximation j seed ν r gp
  refine ⟨H,hm,hi,fun w s sr => uniform w ⟨u*s,mul_nonneg up.le s.coe_nonneg⟩
    (show u*(s:ℝ)≤u*R from mul_le_mul_of_nonneg_left sr up.le),mean.trans ?_⟩
  have thin : q*d≤1 := by dsimp [q];rw [atom,div_mul_cancel₀ _ dp.ne'];linarith only [div_nonneg cn dp.le]
  let b := 16*d*(u*R)^2
  have row (i : Fin n) : (j i:ℝ)*(2*(q*j i)^2*(r:ℝ)^2)≤b := by
    have qn : 0≤q := measureReal_nonneg
    have bound : q*j i≤2 := by linarith only [mul_le_mul_of_nonneg_left (cap i) qn,thin]
    have sq := pow_le_pow_left₀ (mul_nonneg qn (Nat.cast_nonneg _)) bound 2
    calc _ ≤ (2*d)*(2*2^2*(r:ℝ)^2) := by gcongr;exact cap i
         _ = b := by dsimp [b,r];ring
  have count : (T.card:ℝ)≤n := by exact_mod_cast (Finset.card_le_univ T).trans_eq (Fintype.card_fin n)
  have bp : 0≤b := by dsimp [b];positivity
  have tot : (∑ i∈T,(j i:ℝ)*(2*(q*j i)^2*(r:ℝ)^2))≤(n:ℝ)*b := by
    calc _ ≤ ∑ _i∈T,b := sum_le_sum fun i _ => row i
         _ = (T.card:ℝ)*b := by simp
         _ ≤ _ := mul_le_mul_of_nonneg_right count bp
  apply (div_le_div_of_nonneg_right tot gp.le).trans_eq
  apply (div_eq_div_iff gp.ne' kp.ne').mpr
  dsimp only [G,b]
  linear_combination 16*d*(R:ℝ)^2*scale
end GTAll.Clocks
