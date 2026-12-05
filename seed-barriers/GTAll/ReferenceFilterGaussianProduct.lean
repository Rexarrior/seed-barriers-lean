import GTAll.ReferenceWeightedFactors

namespace GTAll.GaussianLimit
open Finset Filter Topology MeasureTheory ProbabilityTheory

/-- Conditional characteristic convergence over a changing environment
filter. Bounds on the maximal summand only need to hold with probability
tending to one, for each fixed positive bound. -/
theorem filtered_conditional_gaussian {T : Type*} (l : Filter T) (I : T → Type*)
    [∀ i,Fintype (I i)] (b : ∀ i,I i → Measure Bool) [∀ i j,IsProbabilityMeasure (b i j)]
    (a : ∀ i,I i → ℝ) {v : ℝ}
    (small : ∀ δ>0,∀ᶠ i in l,∀ j,|a i j|≤δ)
    (var : Tendsto (fun i => ∑ j,(b i j).real {true}*(1-(b i j).real {true})*(a i j)^2) l (𝓝 v))
    (t : ℝ) : Tendsto (fun i => charFun ((Measure.pi (b i)).map (weightedBernoulli (b i) (a i))) t)
      l (𝓝 (Complex.exp (-((v*t^2:ℝ):ℂ)/2))) := by
  let p i (j : I i) := (b i j).real {true}
  let N i := ∑ j,p i j*(1-p i j)*(a i j*t)^2
  let F i := charFun ((Measure.pi (b i)).map (weightedBernoulli (b i) (a i))) t
  let G i := Complex.exp (-(N i:ℂ)/2)
  have V : Tendsto N l (𝓝 (v*t^2)) := by
    simpa only [N,p,mul_pow,←mul_assoc,←sum_mul] using var.mul_const (t^2)
  have gl : Tendsto G l (𝓝 (Complex.exp (-((v*t^2:ℝ):ℂ)/2))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp V).neg.div_const 2)
  have err : Tendsto (fun i => F i-G i) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e ep
    let A := |v*t^2|+1
    have Ap : 0<A := by dsimp [A]; positivity
    have more : v*t^2<A := by dsimp [A]; linarith only [le_abs_self (v*t^2)]
    let m := min 1 (e/(4*A))
    have mp : 0<m := lt_min zero_lt_one (div_pos ep (by positivity))
    have den : 0< |t|+1 := by positivity
    filter_upwards [small (m/(|t|+1)) (div_pos mp den),V.eventually (gt_mem_nhds more)] with i bound limit
    have weight (j : I i) : |a i j*t|≤m := by
      rw [abs_mul]
      exact (mul_le_mul (bound j) (by linarith : |t|≤|t|+1) (abs_nonneg _) (div_nonneg mp.le den.le)).trans_eq (div_mul_cancel₀ _ den.ne')
    have row := GTAll.ERCenter.gaussian_product_error (p i) (fun j => a i j*t) (fun _ => measureReal_nonneg)
      (fun _ => measureReal_le_one) weight (min_le_left 1 _)
    have minus : ‖F i-G i‖≤2*m*N i := by
      dsimp only [F,G]
      rw [weighted_bernoulli_factors]
      simpa only [N,p,Complex.ofReal_sum] using row
    rw [dist_zero_right]
    apply minus.trans_lt
    have upper := (le_div_iff₀ (show 0<4*A by positivity)).mp (min_le_right (1:ℝ) (e/(4*A)))
    change m*(4*A)≤e at upper
    have smaller := mul_lt_mul_of_pos_left limit (show 0<2*m by positivity)
    linarith only [smaller,upper,ep]
  simpa only [zero_add,sub_add_cancel] using err.add gl

end GTAll.GaussianLimit
