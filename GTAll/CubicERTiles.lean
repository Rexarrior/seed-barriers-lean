import GTAll.PassageBudgets

namespace GTAll.CubicPassage
open Finset MeasureTheory GTAll.Marks GTAll.HitTimes GTAll.Rows GTAll.ERCenter GTAll.ERFixedMargin
set_option autoImplicit false

theorem cubic_dyadic_sum {n d L : ℝ} (hn : 0<n) (hd : 0<d) (hl : 0<L) (J : ℕ) :
    let step := fun j : ℕ => L/d^2*2^j
    (∑ j∈range J,(1/(n*d^6*(step j)^5)+1/(n*d^4*(step j)^4)))≤
      (32/31)*d^4/(n*L^5)+(16/15)*d^4/(n*L^4) := by
  let a := d^4/(n*L^5)
  let b := d^4/(n*L^4)
  have a0 : 0≤a := by dsimp [a]; positivity
  have b0 : 0≤b := by dsimp [b]; positivity
  have fifth (j : ℕ) : ((2:ℝ)^j)^5=32^j := by rw [←pow_mul,Nat.mul_comm j,pow_mul]; norm_num
  have fourth (j : ℕ) : ((2:ℝ)^j)^4=16^j := by rw [←pow_mul,Nat.mul_comm j,pow_mul]; norm_num
  have eq (j : ℕ) : 1/(n*d^6*(L/d^2*2^j)^5)+1/(n*d^4*(L/d^2*2^j)^4)=
      a*(1/32)^j+b*(1/16)^j := by
    dsimp [a,b]; simp only [mul_pow,div_pow,one_pow,fifth,fourth]; field_simp; ring
  have geom (r : ℝ) (p : 0≤r) (lt : r<1) : (∑ j∈range J,r^j)≤(1-r)⁻¹ :=
    sum_le_hasSum (range J) (fun j _ => pow_nonneg p j) (hasSum_geometric_of_lt_one p lt)
  change (∑ j∈range J,(1/(n*d^6*(L/d^2*2^j)^5)+1/(n*d^4*(L/d^2*2^j)^4)))≤_
  rw [Finset.sum_congr rfl (fun j (_ : j∈range J) => eq j),sum_add_distrib,←mul_sum,←mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left (geom (1/32) (by norm_num) (by norm_num)) a0
  have h₂ := mul_le_mul_of_nonneg_left (geom (1/16) (by norm_num) (by norm_num)) b0
  norm_num at h₁ h₂
  have comb := add_le_add h₁ h₂
  apply comb.trans_eq
  dsimp [a,b]; ring


variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem cubic_er_tiles (S : Finset V) (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] {d L ρ : ℝ} (dp : 0<d) (Lp : 0<L) (rp : 0<ρ)
    (zero : thresholdCDF ν 0=0) (one : thresholdCDF ν 1≤1/d) (rate : μ.real {true}=d/(Fintype.card V:ℝ))
    (J : ℕ) :
    let N := (Fintype.card V:ℝ)
    let step := fun j : ℕ => L/d^2*2^j
    let E := fun j : ℕ => {w : (V → ℕ) × Innovations m V | ∃ k≤⌊N*(2*step j)⌋₊,ρ*N*d^3*(step j)^3< |centeredCount S ν μ k w|}
    ((Measure.pi (fun _ : V => ν)).prod (innovationLaw m V μ)).real (⋃ j : Fin J,E j)≤
      32/ρ^2*((32/31)*d^4/(N*L^5)+(16/15)*d^4/(N*L^4)) := by
  classical
  let N := (Fintype.card V:ℝ)
  let s := fun j : ℕ => L/d^2*2^j
  let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw m V μ)
  let E := fun j : ℕ => {w : (V → ℕ) × Innovations m V | ∃ k≤⌊N*(2*s j)⌋₊,ρ*N*d^3*(s j)^3< |centeredCount S ν μ k w|}
  have Np : 0<N := by dsimp [N]; positivity
  have sp (j) : 0<s j := by dsimp [s]; positivity
  have bound (j) : P.real (E j)≤32/ρ^2*(1/(N*d^6*(s j)^5)+1/(N*d^4*(s j)^4)) := by
    have x := sp j
    have e : 0<ρ*N*d^3*(s j)^3 := by positivity
    have H := (er_empirical_maximal (n:=m) S ν μ ⌊N*(2*s j)⌋₊ e).1
    have q := er_parameter_rank_bound ν μ dp Np zero one rate ⌊N*(2*s j)⌋₊ (Nat.floor_le (by positivity))
    apply H.trans
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left q (by positivity : 0≤16*N)) (sq_nonneg _)).trans_eq
    field_simp; ring
  change P.real (⋃ j : Fin J,E j)≤_
  apply (measureReal_iUnion_fintype_le _).trans
  apply (sum_le_sum (fun j _ => bound (j : Fin J).val)).trans
  rw [←mul_sum,Fin.sum_univ_eq_sum_range (fun j => 1/(N*d^6*(s j)^5)+1/(N*d^4*(s j)^4))]
  exact mul_le_mul_of_nonneg_left (cubic_dyadic_sum Np dp Lp J) (by positivity)


theorem cubic_er_early (S : Finset V) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {d T r : ℝ}
    (dp : 0<d) (tp : 0<T) (rp : 0<r) (zero : thresholdCDF ν 0=0) (one : thresholdCDF ν 1≤1/d)
    (rate : μ.real {true}=d/(Fintype.card V:ℝ)) :
    let N := (Fintype.card V:ℝ)
    let E := {w : (V → ℕ) × Innovations m V | ∃ k≤⌊N*(T/d^2)⌋₊,r*N/d^3< |centeredCount S ν μ k w|}
    ((Measure.pi (fun _ : V => ν)).prod (innovationLaw m V μ)).real E≤16*(T+T^2/2)/r^2*d^4/N := by
  let N := (Fintype.card V:ℝ)
  have np : 0<N := by dsimp [N]; positivity
  have H := (er_empirical_maximal (n:=m) S ν μ ⌊N*(T/d^2)⌋₊ (show 0<r*N/d^3 by positivity)).1
  have q := er_parameter_rank_bound ν μ dp np zero one rate ⌊N*(T/d^2)⌋₊ (Nat.floor_le (by positivity))
  apply H.trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left q (by positivity : 0≤16*N)) (sq_nonneg _)).trans_eq
  field_simp; ring
end GTAll.CubicPassage
