import GTAll.FirstHitActualMeshCell
import GTAll.PrescribedBrownianUnits
namespace GTAll.Clocks
open MeasureTheory Set Finset Real GTAll.Prescribed
open Classical

theorem first_hit_total_rescaled_rate {N : ℕ} (j : Fin N → ℕ) (T : Finset (Fin N)) {q d G u a : ℝ}
    (qn : 0≤q) (dp : 0<d) (ap : 0<a) (up : 0≤u) (eqG : G=d*a)
    (time : (N:ℝ)*u=a^2) (thin : q*d≤1) (cap : ∀ i,(j i:ℝ)≤2*d) :
    (∑ i∈T,((j i:ℝ)/G)^2*(q*j i))*u≤8 := by
  have gp : 0<G := eqG ▸ mul_pos dp ap
  let v := 2*(2*d/G)^2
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
    dsimp [v]
    rw [eqG]
    field_simp [dp.ne',ap.ne'];linear_combination 8*d^2*time
  exact (mul_le_mul_of_nonneg_right tot up).trans_eq coeff

theorem printed_brownian_first_hit_cell {n : ℕ} (j : Fin (n+1) → ℕ) (seed : Finset (Fin (n+1)))
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {d K c Δ ε : ℝ} (dp : 0<d) (kp : 0<K) (cn : 0≤c)
    (atom : ν.real {1}=(1-c/d)/d) (cap : ∀ i,(j i:ℝ)≤2*d) (mx : ∀ i,i∉seed → (j i:ℝ)≤Δ)
    (Δp : 0<Δ) (ep : 0<ε) (s δ : NNReal) (δp : 0<δ)
    (short : 2*brownianClockUnit (n+1) K*δ≤1) :
    let N := n+1
    let a := brownianSeedUnit N K
    let u := brownianClockUnit N K
    let G := d*a
    let q := ν.real {1}
    let P := Measure.pi fun i => clockRowLaw (j i) ν
    let Z := fun (t : NNReal) (w : ∀ i,(Fin (j i) → ℝ) × ℕ) =>
      ∑ i∈Finset.univ \ seed,((j i:ℝ)/G)*firstRowNet (j i) q ⟨u*t,mul_nonneg
        (by dsimp [u,brownianClockUnit];positivity) t.coe_nonneg⟩ (w i)
    P.real {w | ∃ h≤δ,ε < |Z (s+h) w-Z s w|}≤2*exp (-ε^2/(2*(8*δ+(Δ/G)*ε/3))) := by
  intro N a u G q P Z
  have np : 0<(N:ℝ) := by dsimp [N];positivity
  obtain ⟨ap,up,_,time,_⟩ := brownian_units np kp
  change (N:ℝ)*u=a^2 at time
  have gp : 0<G := mul_pos dp ap
  have thin : q*d≤1 := by dsimp [q];rw [atom,div_mul_cancel₀ _ dp.ne'];linarith only [div_nonneg cn dp.le]
  have qn : 0≤q := measureReal_nonneg
  let start : NNReal := ⟨u*s,mul_nonneg up.le s.coe_nonneg⟩
  let len : NNReal := ⟨u*δ,mul_nonneg up.le δ.coe_nonneg⟩
  have sz : 2*(len:ℝ)≤1 := by
    change 2*(u*δ)≤1
    rw [←mul_assoc];simpa [N,u] using short
  have within i (_ : i∉seed) : q*j i*len≤1 := by
    apply LE.le.trans _ sz
    exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left (cap i) qn,thin]) len.coe_nonneg
  have coeff := first_hit_total_rescaled_rate j (Finset.univ \ seed) qn dp ap up.le (show G=d*a from rfl) time thin cap
  have price := original_first_hit_cell_price j seed ν (fun i => (j i:ℝ)/G) start len
    (div_pos Δp gp) (show 0<8*(δ:ℝ) by positivity) ep (fun i hi => by
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) gp.le)]
      exact div_le_div_of_nonneg_right (mx i hi) gp.le) within (by
        change _*(u*δ)≤8*δ;rw [←mul_assoc];exact mul_le_mul_of_nonneg_right coeff δ.coe_nonneg)
  apply (measureReal_mono (μ:=P) ?_).trans price
  rintro w ⟨h,hd,hit⟩
  let l : NNReal := ⟨u*h,mul_nonneg up.le h.coe_nonneg⟩
  refine ⟨l,mul_le_mul_of_nonneg_left (show (h:ℝ)≤δ from hd) up.le,?_⟩
  have eq : start+l=⟨u*((s+h:NNReal):ℝ),mul_nonneg up.le (s+h).coe_nonneg⟩ := by ext;dsimp [start,l];ring
  rw [eq];exact hit
end GTAll.Clocks
