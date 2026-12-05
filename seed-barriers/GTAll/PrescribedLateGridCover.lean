import GTAll.PrescribedLateOriginalInterval
import GTAll.DyadicEvents

namespace GTAll.ClockMargins
open MeasureTheory Real Finset Set

/-- A bounded physical horizon can be covered by at most n doubling intervals
when its ratio to the initial time is at most n. The final interval is closed
and truncated, including a stop at the endpoint. -/
theorem uniform_doubling_interval_price {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (τ : Ω → ℝ) {s U b : ℝ} (n : ℕ) (sp : 0<s) (room : U≤s*n) (bp : 0≤b)
    (localPrice : ∀ v∈Icc s U,P.real {z | τ z∈Icc v (min (2*v) U)}≤b) :
    P.real {z | τ z∈Icc s U}≤n*b := by
  obtain ⟨_,cover⟩ := GTAll.ERFixedMargin.finite_doubling (β:=U) sp
  let v (i : ℕ) := s*2^i
  let A (i : Fin n) := {z | τ z∈Icc (v i) (min (2*v i) U)}
  have inside : {z | τ z∈Icc s U}⊆⋃ i : Fin n,A i := by
    intro z hz
    obtain ⟨j,_,lo,hi⟩ := cover (τ z) hz
    have less : (2:ℝ)^j≤n := le_of_mul_le_mul_left (lo.trans (hz.2.trans room)) sp
    have jn : j<n := by
      have : (j:ℝ)<(2:ℝ)^j := by exact_mod_cast j.lt_two_pow_self
      exact_mod_cast this.trans_le less
    refine mem_iUnion.mpr ⟨⟨j,jn⟩,lo,le_min ?_ hz.2⟩
    exact hi.le.trans_eq (by dsimp only [v]; rw [pow_succ]; ring)
  have cost (i : Fin n) : P.real (A i)≤b := by
    by_cases order : v i≤U
    · exact localPrice _ ⟨le_mul_of_one_le_right sp.le (one_le_pow₀ (by norm_num : (1:ℝ)≤2)),order⟩
    · have empty : A i=∅ := Set.eq_empty_iff_forall_not_mem.mpr (fun z hz => order (hz.1.trans (hz.2.trans (min_le_right _ _))))
      rw [empty,measureReal_empty]; exact bp
  exact (measureReal_mono inside).trans ((measureReal_iUnion_fintype_le A).trans
    ((sum_le_sum (s:=univ) (fun i _ => cost i)).trans_eq (by simp)))

/-- Explicit number of grid points in a truncated late dyadic interval
for tolerance ρ n d K h². This uses the actual ceiling and both endpoints. -/
theorem late_dyadic_grid_card {n d K h r ρ lo : ℝ} (np : 1≤n) (d1 : 1≤d) (lp : 0<lo)
    (hp : 0<h) (rp : 0<ρ) (hr : h≤r) (right : r≤2*h) (coef : lo*d^2≤K) (many : 1≤n*h) :
    ((⌈4*(r-h)*(n*(2*d)^2)/(ρ*n*d*K*h^2)⌉₊+1:ℕ):ℝ)≤(2+16/(ρ*lo))*n := by
  have dn := zero_lt_one.trans_le d1
  have nn := zero_lt_one.trans_le np
  have kp := (mul_pos lp (sq_pos_of_pos dn)).trans_le coef
  let g := 4*(r-h)*(n*(2*d)^2)/(ρ*n*d*K*h^2)
  have gn : 0≤g := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hr))
    (mul_nonneg nn.le (sq_nonneg _))) (by positivity)
  have base : g≤16*d/(ρ*K*h) := by
    calc g ≤ 4*h*(n*(2*d)^2)/(ρ*n*d*K*h^2) := by
           apply div_le_div_of_nonneg_right _ (by positivity)
           exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [right] : r-h≤h) (by norm_num)) (by positivity)
         _ = _ := by field_simp; ring
  have denom : lo*d≤K := (mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_right d1 dn.le] : d≤d^2) lp.le).trans coef
  have large : d≤n*K*h/lo := (le_div_iff₀ lp).mpr (by
    nlinarith only [denom,mul_le_mul_of_nonneg_left many kp.le])
  have div : 16*d/(ρ*K*h)≤16/(ρ*lo)*n := by
    apply (div_le_iff₀ (by positivity : 0<ρ*K*h)).mpr
    have both := mul_le_mul_of_nonneg_left large (by norm_num : (0:ℝ)≤16)
    exact both.trans_eq (by field_simp; ring)
  have rounded := Nat.ceil_lt_add_one gn
  change ((⌈g⌉₊+1:ℕ):ℝ)≤_
  push_cast
  linarith only [rounded,base.trans div,np]
end GTAll.ClockMargins
