import GTAll.ClockMoments

namespace GTAll.Clocks

open Finset MeasureTheory ProbabilityTheory GTAll.Rows

theorem count_le_degree {j : ℕ} (u : ℝ) (x : Fin j → ℝ) : ringCount u x≤j :=
  (card_filter_le _ _).trans_eq (by simp)

theorem clock_function_integrable (j : ℕ) (u : ℝ) (f : ℕ → ℝ) :
    Integrable (fun x => f (ringCount u x)) (Measure.pi (fun _ : Fin j => lifetime)) := by
  let C := ∑ k∈range (j+1),|f k|
  apply (integrable_const C).mono' ((measurable_of_countable f).comp (measurable_ring j u)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  exact single_le_sum (fun i _ => abs_nonneg (f i)) (mem_range.mpr (Nat.lt_succ_of_le (count_le_degree u x)))

theorem variance_about_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : MemLp Y 2 μ) (c : ℝ) :
    variance Y μ≤∫ w,(c-Y w)^2 ∂μ := by
  have eq (w : Ω) : (c-Y w)^2=(Y w)^2-(2*c)*Y w+c^2 := by ring
  have h := hY.integrable one_le_two
  simp_rw [eq]
  have int : Integrable (fun w => (Y w)^2-(2*c)*Y w) μ := hY.integrable_sq.sub (h.const_mul _)
  rw [variance_def' hY,integral_add int (integrable_const _),
    integral_sub hY.integrable_sq (h.const_mul _),integral_const_mul,integral_const]
  simp only [measureReal_univ_eq_one,one_smul,Pi.pow_apply]
  nlinarith [sq_nonneg ((∫ w,Y w ∂μ)-c)]

/-- Single-row variance bound with exactly the manuscript's threshold-one, one-hit
    and second-factorial-moment terms. No bound on the positive threshold is needed. -/
theorem inactive_variance (j : ℕ) {u : ℝ} (hu : 0≤u) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (positive : ∀ᵐ r ∂ν,0<r) :
    let z := hitProb u
    variance (inactiveEnds j u) (clockRowLaw j ν)≤
      min ((j:ℝ)^2) (ν.real {1}*j^3*z+j*z+j^4*z^2/2) := by
  let P := Measure.pi (fun _ : Fin j => lifetime)
  let M := clockRowLaw j ν
  let Y := inactiveEnds j u
  let z := hitProb u
  have rangeY : ∀ᵐ w ∂M,Y w∈Set.Icc 0 (j:ℝ) := Filter.Eventually.of_forall (fun w => by
    have sz : (ringCount u w.1:ℝ)≤j := by exact_mod_cast count_le_degree u w.1
    dsimp [Y,inactiveEnds]; split_ifs <;> constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (ringCount u w.1),Nat.cast_nonneg (α:=ℝ) j])
  have hy := (inactive_integrable j u ν).aestronglyMeasurable
  have lp : MemLp Y 2 M := memLp_of_bounded rangeY hy 2
  apply le_min
  · have bound := variance_le_sq_of_bounded rangeY hy.aemeasurable
    dsimp [M,Y] at bound; nlinarith [sq_nonneg (j:ℝ)]
  let f := fun k : ℕ => (j:ℝ)^2*k
  let g := fun r : ℕ => if r=1 then (1:ℝ) else 0
  let h := fun k : ℕ => (k:ℝ)+(j:ℝ)^2*(k*(k-1:ℝ))/2
  have ig : Integrable g ν := (integrable_const (μ:=ν) (1:ℝ)).mono'
    (measurable_of_countable g).aestronglyMeasurable (Filter.Eventually.of_forall (fun r => by
      dsimp [g]; split_ifs <;> norm_num))
  have A := Integrable.mul_prod (clock_function_integrable j u f) ig
  have B := Integrable.mul_prod (clock_function_integrable j u h) (integrable_const (μ:=ν) (1:ℝ))
  have upper : (∫ w,(j-Y w)^2 ∂M)≤
      ∫ w : (Fin j → ℝ) × ℕ,f (ringCount u w.1)*g w.2+h (ringCount u w.1)*1 ∂M := by
    apply integral_mono_ae ((memLp_const (j:ℝ) |>.sub lp).integrable_sq) (A.add B)
    have ae : ∀ᵐ w ∂M,0<w.2 := (Measure.quasiMeasurePreserving_snd (μ:=P) (ν:=ν)).tendsto_ae positive
    filter_upwards [ae] with w hr
    have dom := loss_envelope (count_le_degree u w.1) hr
    by_cases eq : w.2=1 <;> simpa [Y,inactiveEnds,f,g,h,eq,mul_assoc,add_assoc] using dom
  have gm : (∫ r,g r ∂ν)=ν.real {1} := by
    have e : g=({1}:Set ℕ).indicator (fun _ => (1:ℝ)) := by funext r; simp [g,Set.indicator_apply]
    rw [e,integral_indicator (measurableSet_singleton _),setIntegral_const]; simp [smul_eq_mul]
  let X := fun w : Fin j → ℝ => (ringCount u w:ℝ)
  have first : (∫ w,X w ∂P)=j*z := (clock_payoff j hu (fun k => (k:ℝ))).trans
    (by simpa using (factorial_payoffs z j 0).1)
  have second : (∫ w,X w*(X w-1) ∂P)=j*(j-1:ℝ)*z^2 := (clock_payoff j hu (fun k => (k:ℝ)*(k-1))).trans
    (by simpa using (factorial_payoffs z j 0).2)
  have fi : (∫ w,f (ringCount u w) ∂P)=(j:ℝ)^2*(j*z) := by rw [←first,←integral_const_mul]
  have hi : (∫ w,h (ringCount u w) ∂P)=j*z+(j:ℝ)^2/2*(j*(j-1:ℝ)*z^2) := by
    have eq (w : Fin j → ℝ) : h (ringCount u w)=X w+((j:ℝ)^2/2)*(X w*(X w-1)) := by dsimp [h,X]; ring
    simp_rw [eq]
    rw [integral_add (clock_function_integrable j u (fun k => (k:ℝ)))
      ((clock_function_integrable j u (fun k => (k:ℝ)*(k-1))).const_mul _),integral_const_mul,first,second]
  dsimp only [M,clockRowLaw] at upper
  rw [integral_add A B,integral_prod_mul (fun x => f (ringCount u x)) g,
    integral_prod_mul (fun x => h (ringCount u x)) (fun _ : ℕ => (1:ℝ)),gm,integral_const,measureReal_univ_eq_one,one_smul,mul_one] at upper
  change _≤(∫ w,f (ringCount u w) ∂P)*ν.real {1}+(∫ w,h (ringCount u w) ∂P) at upper
  rw [fi,hi] at upper
  apply (variance_about_const Y lp j).trans (upper.trans ?_)
  change _≤ν.real {1}*j^3*z+j*z+j^4*z^2/2
  nlinarith [mul_nonneg (show 0≤(j:ℝ)^3 by positivity) (sq_nonneg z)]

end GTAll.Clocks
