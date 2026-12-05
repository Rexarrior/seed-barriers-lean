import GTAll.AnnealedGaussianRank
import GTAll.ReferenceCharacteristicLimit

namespace GTAll.ERCenter
open Finset MeasureTheory Complex Filter Topology GTAll.Marks GTAll.Rows
open Classical

/-- Original-graph one-rank characteristic-function limit for triangular
threshold and edge laws after normalization by a diverging scale. Both
the exact varying binomial parameter and deterministic rank remain visible. -/
theorem physical_rank_characteristic_limit (r : ℕ → ℕ) (S : ∀ n,Finset (Fin n))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (a : ℕ → ℝ) {s : ℝ} (zero : Tendsto a atTop (𝓝 0))
    (variance : Tendsto (fun n =>
      let q := bin ((μ n).real {true}) (r n) (thresholdCDF (ν n))
      let m := Fintype.card {v : Fin n // v∉S n}
      (m:ℝ)*q*(1-q)*(a n)^2) atTop (𝓝 s)) :
    Tendsto (fun n =>
      let q := bin ((μ n).real {true}) (r n) (thresholdCDF (ν n))
      let m := Fintype.card {v : Fin n // v∉S n}
      let P := (Measure.pi (fun _ : Fin n => ν n)).prod (innovationLaw n (Fin n) (μ n))
      let X (w : (Fin n → ℕ) × Innovations n (Fin n)) := lastingCount (S n) w.1 (fullTape (S n) w.1 w.2) (r n)
      ∫ w,Complex.exp ((((X w:ℝ)-m*q)*a n:ℝ)*I) ∂P) atTop (𝓝 (Complex.exp (-(s:ℂ)/2))) := by
  let q n := bin ((μ n).real {true}) (r n) (thresholdCDF (ν n))
  let m n := Fintype.card {v : Fin n // v∉S n}
  let V n : ℝ := (m n:ℝ)*q n*(1-q n)*(a n)^2
  let G n := Complex.exp (-(V n:ℂ)/2)
  let F n := ∫ w : (Fin n → ℕ) × Innovations n (Fin n),Complex.exp
    ((((lastingCount (S n) w.1 (fullTape (S n) w.1 w.2) (r n):ℝ)-(m n:ℝ)*q n)*a n:ℝ)*I)
    ∂(Measure.pi (fun _ : Fin n => ν n)).prod (innovationLaw n (Fin n) (μ n))
  have vlim : Tendsto V atTop (𝓝 s) := variance
  have g : Tendsto G atTop (𝓝 (Complex.exp (-(s:ℂ)/2))) := Complex.continuous_exp.continuousAt.tendsto.comp
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp vlim).neg.div_const 2)
  have az : Tendsto (fun n => |a n|) atTop (𝓝 0) := by simpa only [abs_zero] using zero.abs
  have price : Tendsto (fun n => 2*|a n| *V n) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using ((tendsto_const_nhds.mul az).mul vlim : Tendsto _ _ (𝓝 (2*0*s)))
  have diff : Tendsto (fun n => F n-G n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ price
    filter_upwards [az.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with n small
    exact original_gaussian_rank_error n (r n) (S n) (ν n) (μ n) small.le
  simpa only [sub_add_cancel,zero_add] using diff.add g

end GTAll.ERCenter
