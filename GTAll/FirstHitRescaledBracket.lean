import GTAll.FirstHitJointQuadratic
import GTAll.FirstHitJointJumps
import GTAll.PrescribedBrownianUnits
namespace GTAll.Clocks
open MeasureTheory Set Finset GTAll.Prescribed Real
open Classical

theorem first_hit_compact_bracket_density {n : ℕ} (j : Fin (n+1) → ℕ) (seed : Finset (Fin (n+1)))
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {d K c : ℝ} (dp : 0<d) (kp : 0<K) (cn : 0≤c)
    (atom : ν.real {1}=(1-c/d)/d) (cap : ∀ i,(j i:ℝ)≤2*d) :
    let N := n+1
    let a := brownianSeedUnit N K
    let u := brownianClockUnit N K
    let G := d*a
    let T := Finset.univ \ seed
    let q := ν.real {1}
    let B := fun (s : NNReal) (w : ∀ i,(Fin (j i) → ℝ) × ℕ) =>
      ∑ i∈T,((j i:ℝ)/G)^2*firstRowExposure (j i) q (u*s) (w i)
    ∀ w s t,s≤t → B t w-B s w≤8*((t:ℝ)-(s:ℝ)) := by
  intro N a u G T q B
  have np : 0<(N:ℝ) := by dsimp [N];positivity
  obtain ⟨ap,up,_,time,_⟩ := brownian_units np kp
  change (N:ℝ)*u=a^2 at time
  have gp : 0<G := mul_pos dp ap
  have thin : q*d≤1 := by dsimp [q];rw [atom,div_mul_cancel₀ _ dp.ne'];linarith only [div_nonneg cn dp.le]
  have raw := (original_joint_first_hit_bracket j seed ν (fun i => (j i:ℝ)/G)).2.2.2
  intro w s t st
  let sn : NNReal := ⟨u*s,mul_nonneg up.le s.coe_nonneg⟩
  let tn : NNReal := ⟨u*t,mul_nonneg up.le t.coe_nonneg⟩
  have cell := raw w sn tn (show u*(s:ℝ)≤u*t from mul_le_mul_of_nonneg_left st up.le)
  apply cell.trans
  let v := 2*(2*d/G)^2
  have qn : 0≤q := measureReal_nonneg
  have one i : ((j i:ℝ)/G)^2*(q*j i)≤v := by
    have capd := div_le_div_of_nonneg_right (cap i) gp.le
    have hz : q*j i≤2 := by linarith only [mul_le_mul_of_nonneg_left (cap i) qn,thin]
    exact (mul_le_mul (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) gp.le) capd 2) hz
      (mul_nonneg qn (Nat.cast_nonneg _)) (sq_nonneg _)).trans_eq (mul_comm _ _)
  have count : (T.card:ℝ)≤N := by exact_mod_cast (Finset.card_le_univ T).trans_eq (Fintype.card_fin N)
  have tot : (∑ i∈T,((j i:ℝ)/G)^2*(q*j i))≤(N:ℝ)*v := by
    calc _ ≤ ∑ _i∈T,v := sum_le_sum (fun i _ => one i)
         _ = (T.card:ℝ)*v := by simp
         _ ≤ _ := mul_le_mul_of_nonneg_right count (by dsimp [v];positivity)
  have coeff : (N:ℝ)*v*u=8 := by
    dsimp [v,G]
    field_simp [dp.ne',ap.ne'];linear_combination 8*d^2*time
  change (∑ i∈T,((j i:ℝ)/G)^2*(q*j i))*(u*t-u*s)≤_
  rw [←mul_sub]
  apply (mul_le_mul_of_nonneg_right tot (mul_nonneg up.le (sub_nonneg.mpr (show (s:ℝ)≤t from st)))).trans_eq
  rw [←mul_assoc,coeff]
end GTAll.Clocks
