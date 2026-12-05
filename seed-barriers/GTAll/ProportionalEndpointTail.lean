import GTAll.WindowResidualChernoff
namespace GTAll.Endpoints
open Finset Filter Topology Set MeasureTheory Real GTAll.Marks GTAll.ERCenter

/-- The printed proportional threshold exponent, at one vertex, with
its original binomial law and arbitrary threshold distribution. -/
theorem proportional_one_vertex {ρ β d : ℝ} (rp : 0<ρ) (gap : ρ<β) (dp : 0<d)
    (t : ℕ) (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (lower : (ρ+3*(β-ρ)/4)*d≤(t:ℝ)*μ.real {true})
    (upper : (t:ℝ)*μ.real {true}≤2*β*d)
    (scale : log 2≤((β-ρ)^2/(16*β))*d) :
    (ν.prod (binomLaw (Fin t) μ)).real {z | z.2<z.1}≤
      ν.real {r | ρ*d<(r:ℝ)}+exp (-((β-ρ)^2*d/(16*β))) := by
  let a := 3*(β-ρ)/4
  let b := (β-ρ)^2/(16*β)
  let p := μ.real {true}
  have bp := rp.trans gap
  have delta : 0<β-ρ := sub_pos.mpr gap
  have ap : 0<a := by dsimp only [a]; positivity
  have bn : 0≤b := by dsimp only [b]; positivity
  change log 2≤b*d at scale
  have pos : 0≤p := measureReal_nonneg
  have rest : 0≤1-p := sub_nonneg.mpr measureReal_le_one
  have cut := residual_tail_split t (ρ*d) (a*d) (mul_pos ap dp) ν μ (by
    dsimp only [a]; linarith only [lower])
  apply cut.trans (add_le_add_left _ _)
  let D := 2*((t:ℝ)*p*(1-p)+a*d/3)
  have Dp : 0<D := by dsimp only [D]; positivity
  have var := (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg t) pos) (sub_le_self _ pos)).trans upper
  have am : a≤3*β/4 := by dsimp only [a]; linarith only [rp]
  have price : D≤(9/2)*β*d := by
    dsimp only [D]
    nlinarith only [var,mul_le_mul_of_nonneg_right am dp.le]
  have exponential : 2*b*d≤(a*d)^2/D := by
    apply (le_div_iff₀ Dp).mpr
    calc
      _ ≤ (2*b*d)*((9/2)*β*d) := mul_le_mul_of_nonneg_left price (by positivity)
      _ = _ := by dsimp only [b,a]; field_simp [bp.ne']; ring
  nth_rw 1 [←exp_log (show 0<(2:ℝ) by norm_num)]
  rw [←exp_add]
  apply exp_le_exp.mpr
  change log 2+ -(a*d)^2/D≤ -((β-ρ)^2*d/(16*β))
  have key : (β-ρ)^2*d/(16*β)=b*d := by dsimp only [b]; ring
  rw [key]
  linarith only [exponential,scale,show -(a*d)^2/D= -((a*d)^2/D) by ring]

/-- The vertex average with the same constant for heterogeneous integer
threshold laws and heterogeneous numbers of independent Bernoulli trials. -/
theorem proportional_average {ρ β d : ℝ} (rp : 0<ρ) (gap : ρ<β) (dp : 0<d)
    {n : ℕ} (np : 0<n) (t : Fin n → ℕ) (ν : Fin n → Measure ℕ) (μ : Fin n → Measure Bool)
    [∀ i,IsProbabilityMeasure (ν i)] [∀ i,IsProbabilityMeasure (μ i)]
    (lower : ∀ i,(ρ+3*(β-ρ)/4)*d≤(t i:ℝ)*(μ i).real {true})
    (upper : ∀ i,(t i:ℝ)*(μ i).real {true}≤2*β*d)
    (scale : log 2≤((β-ρ)^2/(16*β))*d) :
    (∑ i,((ν i).prod (binomLaw (Fin (t i)) (μ i))).real {z | z.2<z.1})/n≤
      (∑ i,(ν i).real {r | ρ*d<(r:ℝ)})/n+exp (-((β-ρ)^2*d/(16*β))) := by
  have raw := sum_le_sum (s:=univ) (fun i _ => proportional_one_vertex rp gap dp (t i) (ν i) (μ i) (lower i) (upper i) scale)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at raw
  have npos : 0<(n:ℝ) := by exact_mod_cast np
  apply (div_le_iff₀ npos).mpr
  convert raw using 1
  field_simp [npos.ne']
  ring
end GTAll.Endpoints
