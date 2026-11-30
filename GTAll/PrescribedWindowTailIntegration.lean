import GTAll.AnnealedTightMoments
import Mathlib.Analysis.SpecificLimits.Normed

namespace GTAll.Clocks
open MeasureTheory Finset Set

/-- A single numerical constant for all the finite, normalized stopped suprema. -/
noncomputable def exponentialSquarePrice :=
  4+36*∑' j : ℕ,((j:ℝ)^2+1)*Real.exp (-1)^j

/-- Integrate a normalized exponential tail without imposing a uniform deterministic
bound on the variables. The finite envelope is allowed to depend on the model. -/
theorem normalized_tail_second_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (meas : Measurable X) (non : ∀ x,0≤X x)
    (bounded : ∃ M,∀ x,X x≤M) {h : ℝ} (large : 1≤h)
    (tail : ∀ t : ℝ,1≤t → μ.real {x | 1+t*h<X x}≤2*Real.exp (-t)) :
    Integrable (fun x => (X x)^2) μ ∧ (∫ x,(X x)^2 ∂μ)≤exponentialSquarePrice*h^2 := by
  classical
  obtain ⟨M,cap⟩ := bounded
  have integ : Integrable (fun x => (X x)^2) μ := (integrable_const (μ:=μ) (M^2)).mono' (meas.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (non x) (cap x) 2)
  refine ⟨integ,?_⟩
  let E (j : ℕ) := {x | 1+((j:ℝ)+1)*h<X x}
  let price (j : ℕ) := ((j:ℝ)+3)^2*h^2
  let F (j : ℕ) := (E j).indicator (fun _ : Ω => price j)
  have sets j : MeasurableSet (E j) := measurableSet_lt measurable_const meas
  have pay j : Integrable (F j) μ := (integrable_const _).indicator (sets j)
  have posF j x : 0≤F j x := by
    by_cases yes : x∈E j
    · simp [F,yes,price,mul_nonneg (sq_nonneg _) (sq_nonneg _)]
    · simp [F,yes]
  have cover (N : ℕ) (x : Ω) (hx : X x≤1+((N:ℝ)+1)*h) :
      (X x)^2≤4*h^2+∑ j∈range N,F j x := by
    induction N with
    | zero =>
      simp only [Nat.cast_zero,zero_add,one_mul] at hx
      have s := pow_le_pow_left₀ (non x) (show X x≤2*h by linarith) 2
      simpa [show 4*h^2=(2*h)^2 by ring] using s
    | succ N ih =>
      rw [sum_range_succ]
      by_cases small : X x≤1+((N:ℝ)+1)*h
      · linarith only [ih small,posF N x]
      · have big : x∈E N := lt_of_not_ge small
        have top : X x≤((N:ℝ)+3)*h := by push_cast at hx; linarith
        have s := pow_le_pow_left₀ (non x) top 2
        simp only [F,indicator_of_mem big,price]
        have nn := sum_nonneg (s:=range N) (fun j _ => posF j x)
        nlinarith only [s,nn,sq_nonneg h]
  obtain ⟨N,full⟩ := exists_nat_gt M
  have envelope x : (X x)^2≤4*h^2+∑ j∈range N,F j x := by
    apply cover
    have nh := mul_le_mul_of_nonneg_left large (by positivity : 0≤(N:ℝ)+1)
    linarith only [nh,cap x,full]
  have int := integral_mono integ ((integrable_const _).add (integrable_finset_sum _ (fun j _ => pay j))) envelope
  change (∫ x,(X x)^2 ∂μ) ≤ ∫ x,4*h^2+∑ j∈range N,F j x ∂μ at int
  rw [integral_add (integrable_const _) (integrable_finset_sum _ (fun j _ => pay j)),
      integral_const,integral_finset_sum _ (fun j _ => pay j)] at int
  simp only [measureReal_univ_eq_one,one_smul] at int
  let q := Real.exp (-1)
  let g (j : ℕ) := ((j:ℝ)^2+1)*q^j
  have qpos : 0≤q := (Real.exp_pos _).le
  have qsmall : ‖q‖<1 := by rw [Real.norm_eq_abs,abs_of_nonneg qpos]; exact Real.exp_lt_one_iff.mpr (by norm_num)
  have summ : Summable g := by
    simpa [g,add_mul] using (summable_pow_mul_geometric_of_norm_lt_one 2 qsmall).add (summable_geometric_of_norm_lt_one qsmall)
  have each (j : ℕ) : (∫ x,F j x ∂μ)≤(36*h^2)*g j := by
    dsimp only [F]
    rw [integral_indicator (sets j),setIntegral_const,smul_eq_mul]
    have jt : (1:ℝ)≤(j:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have T := tail ((j:ℝ)+1) jt
    change μ.real (E j)≤_ at T
    have qpow : Real.exp (-(j:ℝ))=q^j := by
      rw [←Real.exp_nat_mul]; congr 1; ring
    have ex : Real.exp (-((j:ℝ)+1))≤q^j := (Real.exp_le_exp.mpr (by linarith : -((j:ℝ)+1)≤-(j:ℝ))).trans_eq qpow
    have prob := T.trans (mul_le_mul_of_nonneg_left ex (by norm_num))
    have cost := mul_le_mul_of_nonneg_right prob (show 0≤price j by dsimp [price]; positivity)
    have poly : ((j:ℝ)+3)^2≤18*((j:ℝ)^2+1) := by nlinarith [sq_nonneg ((j:ℝ)-1)]
    have eq := mul_le_mul_of_nonneg_right poly (show 0≤2*q^j*h^2 by positivity)
    dsimp only [price,g] at *
    nlinarith only [cost,eq]
  apply int.trans
  have sum := sum_le_sum (s:=range N) (fun j _ => each j)
  rw [←mul_sum] at sum
  have all := summ.sum_le_tsum (range N) (fun i _ => by dsimp [g]; positivity)
  have scaled := mul_le_mul_of_nonneg_left all (show 0≤36*h^2 by positivity)
  change _≤(4+36*∑' j,g j)*h^2
  linarith only [sum,scaled]

end GTAll.Clocks
