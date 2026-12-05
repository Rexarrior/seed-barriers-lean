import GTAll.OrdinaryCountBand
import GTAll.BernsteinAbsolute

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory
open Classical

/-- Bernstein for the actual count of threshold-one labels; no bounded
    support assumption on the threshold law. -/
theorem ordinary_count_bernstein (n : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] {e : ℝ} (ep : 0<e) :
    let P := Measure.pi (fun _ : Fin n => ν)
    let q := ν.real {1}
    P.real {R | e≤|(((univ.filter (fun i : Fin n => R i=1)).card:ℝ))-n*q|} ≤
      2*Real.exp (-(e^2)/(2*(n*q+e/3))) := by
  let f (r : ℕ) : ℝ := if r=1 then 1 else 0
  let q := ν.real {1}
  have mean : (∫ x,f x ∂ν)=q := by
    have eq : f=({1} : Set ℕ).indicator (fun _ => (1:ℝ)) := by funext x; simp [f,Set.indicator_apply]
    rw [eq,integral_indicator (measurableSet_singleton _),setIntegral_const]; simp [q]
  have square : (fun x => (f x)^2)=f := by funext x; by_cases eq : x=1 <;> simp [f,eq]
  have lp : MemLp f 2 ν := MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable 1
    (.of_forall (fun x => by by_cases eq : x=1 <;> simp [f,eq]))
  have v : variance f ν≤q := by
    rw [variance_def' lp]
    change (∫ x,(fun y => (f y)^2) x ∂ν)-_≤_
    rw [square,mean]
    exact sub_le_self _ (sq_nonneg _)
  have budget : (∑ _i : Fin n,variance f ν)≤(n:ℝ)*q := by
    simpa [nsmul_eq_mul] using (sum_le_sum (s:=(univ : Finset (Fin n))) (fun _ _ => v))
  have b := GTAll.Concentration.centered_product_bernstein (fun _ : Fin n => ν)
    (fun _ => f) (fun _ => measurable_of_countable f) (B:=1) zero_lt_one
    (mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg) ep (fun _ x => by by_cases h : x=1 <;> simp [f,h]) budget
  have count (R : Fin n → ℕ) : (∑ i,f (R i))=((univ.filter (fun i => R i=1)).card:ℝ) := by
    simp [f,←Finset.sum_filter]
  simpa only [count,mean,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one_mul] using b

/-- Model count-band bound with the advertised exponential n/d³
    and explicit constant c²/192. -/
theorem ordinary_slack_bernstein (n : ℕ) (np : 0<n) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {c d : ℝ} (cp : 0<c) (dp : 0<d) (cd : c≤d) (law : ν.real {1}=(1-c/d)/d) :
    let P := Measure.pi (fun _ : Fin n => ν)
    let M (R : Fin n → ℕ) := (univ.filter (fun i => R i=1)).card
    P.real {R | c/8≤|d*(1-(M R:ℝ)*(d/n))-c|} ≤ 2*Real.exp (-(c^2*(n:ℝ)/(192*d^3))) := by
  let P := Measure.pi (fun _ : Fin n => ν)
  let q := ν.real {1}
  let M (R : Fin n → ℕ) := (univ.filter (fun i => R i=1)).card
  let e := c*n/(8*d^2)
  have rn : 0<(n:ℝ) := by exact_mod_cast np
  have ep : 0<e := by dsimp [e]; positivity
  have qp : 0≤q := measureReal_nonneg
  have small : q≤1/d := by dsimp [q]; rw [law]; gcongr; linarith [div_nonneg cp.le dp.le]
  have ev : {R | c/8≤|d*(1-(M R:ℝ)*(d/n))-c|}={R | e≤|(M R:ℝ)-n*q|} := by
    ext R
    have eq : d*(1-(M R:ℝ)*(d/n))-c= -(d^2/n)*((M R:ℝ)-n*q) := by
      dsimp [q]; rw [law]; field_simp [rn.ne',dp.ne']; ring
    simp only [Set.mem_setOf_eq,eq,abs_mul,abs_neg,abs_of_nonneg (div_nonneg (sq_nonneg _) rn.le)]
    have scale : 0<d^2/(n:ℝ) := by positivity
    have id : e*(d^2/n)=c/8 := by dsimp [e]; field_simp; ring
    rw [←id,mul_comm (d^2/n),mul_le_mul_right scale]
  have cap : e≤(n:ℝ)/(8*d) := by
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cd rn.le) (by positivity)).trans_eq
      (by field_simp; ring)
  let V := n*q
  have Vp : 0≤V := mul_nonneg rn.le qp
  have Vb : V≤(n:ℝ)/d := by simpa [V,div_eq_mul_inv] using mul_le_mul_of_nonneg_left small rn.le
  have den : 2*(V+e/3)≤3*((n:ℝ)/d) := by
    have pos : 0≤(n:ℝ)/d := div_nonneg rn.le dp.le
    have eq : (n:ℝ)/(8*d)=(n/d)/8 := by ring
    rw [eq] at cap; linarith
  have nz : 0<2*(V+e/3) := by positivity
  have expBound : c^2*(n:ℝ)/(192*d^3)≤e^2/(2*(V+e/3)) := by
    have qpos : 0≤c^2*(n:ℝ)/(192*d^3) := by positivity
    apply (le_div_iff₀ nz).mpr
    exact (mul_le_mul_of_nonneg_left den qpos).trans_eq (by dsimp [e]; field_simp; ring)
  change P.real _ ≤ _
  rw [ev]
  exact (ordinary_count_bernstein n ν ep).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg expBound)) (by norm_num))

end GTAll.Quenched
