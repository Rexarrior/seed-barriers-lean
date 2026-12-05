import GTAll.ERMarkedVariance
import GTAll.BernsteinAbsolute

namespace GTAll.ERCenter
open Finset MeasureTheory ProbabilityTheory GTAll.Marks GTAll.Rows
open Classical

/-- Bernstein's inequality for the exact finite binomial law of count rows,
with the true summed variance in the denominator. -/
theorem binomial_count_tail (I : Type*) [Fintype I] (μ : Measure Bool) [IsProbabilityMeasure μ] {e : ℝ} (ep : 0<e) :
    let p := μ.real {true}
    let m : ℝ := Fintype.card I
    (binomLaw I μ).real {k : ℕ | e≤|(k:ℝ)-m*p|}≤2*Real.exp (-(e^2)/(2*(m*p*(1-p)+e/3))) := by
  let p := μ.real {true}
  let F := ({true}:Set Bool).indicator (fun _ => (1:ℝ))
  let m : ℝ := Fintype.card I
  have lo : 0≤p := measureReal_nonneg
  have hi : p≤1 := measureReal_le_one
  have range (b : Bool) : F b∈Set.Icc 0 1 := by cases b <;> simp [F,Set.indicator_apply]
  have lp : MemLp F 2 μ := MemLp.of_bound (measurable_of_countable F).aestronglyMeasurable 1
    (.of_forall (fun b => (Real.norm_of_nonneg (range b).1).le.trans (range b).2))
  have mean : (∫ x,F x ∂μ)=p := by
    rw [integral_indicator MeasurableSet.of_discrete,setIntegral_const]; simp [p]
  have sq : F^2=F := by funext b; cases b <;> simp [F,Set.indicator_apply]
  have var : variance F μ=p*(1-p) := by rw [variance_def' lp,sq,mean]; ring
  have cost : ∑ _ : I,variance F μ≤m*p*(1-p) := by simp [var,m,nsmul_eq_mul,mul_assoc]
  have bd := GTAll.Concentration.centered_product_bernstein (fun _ : I => μ) (fun _ => F)
    (fun _ => measurable_of_countable F) zero_lt_one
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) lo) (sub_nonneg.mpr hi)) ep (fun _ b => range b) cost
  let cnt (x : I → Bool) := (univ.filter (fun i => x i=true)).card
  have count (x : I → Bool) : (∑ i,F (x i))=(cnt x:ℝ) := by simp [F,cnt,Set.indicator_apply,←sum_filter]
  change ((Measure.pi (fun _ : I => μ)).map cnt).real {k : ℕ | e≤|(k:ℝ)-m*p|}≤_
  rw [map_measureReal_apply (measurable_of_countable cnt) MeasurableSet.of_discrete]
  simpa only [count,mean,sum_const,card_univ,nsmul_eq_mul,one_mul] using bd

/-- Physical count concentration at any deterministic rank and seed set.
The same original graph bits and infinite post-stop completion determine X. -/
theorem original_rank_bernstein {V : Type*} [Fintype V] [DecidableEq V] (n t : ℕ)
    (S : Finset V) (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {e : ℝ} (ep : 0<e) :
    let m : ℝ := Fintype.card {v : V // v∉S}
    let q := bin (μ.real {true}) t (thresholdCDF ν)
    let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
    let X (w : (V → ℕ) × Innovations n V) := lastingCount S w.1 (fullTape S w.1 w.2) t
    P.real {w | e≤|(X w:ℝ)-m*q|}≤2*Real.exp (-(e^2)/(2*(m*q*(1-q)+e/3))) := by
  let b := hitLaw t t ν μ
  haveI : IsProbabilityMeasure b := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
  let X (w : (V → ℕ) × Innovations n V) := lastingCount S w.1 (fullTape S w.1 w.2) t
  have xm : Measurable X := by
    let f := fun w : (V → ℕ) × Innovations n V => (w.1,prefixTape t (fullTape S w.1 w.2))
    have mf : Measurable f := measurable_fst.prodMk ((prefix_measurable t).comp (fullTape_measurable S))
    exact (measurable_of_countable (fun w => nonseedCount S w.1 w.2 t)).comp mf
  let q := bin (μ.real {true}) t (thresholdCDF ν)
  let m : ℝ := Fintype.card {v : V // v∉S}
  let event := {j : ℕ | e≤|(j:ℝ)-m*q|}
  have law : P.map X=binomLaw {v : V // v∉S} b := full_count_law S ν μ t
  change P.real (X ⁻¹' event)≤_
  rw [←map_measureReal_apply xm MeasurableSet.of_discrete,law]
  have bound := binomial_count_tail {v : V // v∉S} b ep
  dsimp only at bound
  have hit : b.real {true}=q := threshold_crossing_real t ν μ
  rw [hit] at bound
  exact bound

end GTAll.ERCenter
