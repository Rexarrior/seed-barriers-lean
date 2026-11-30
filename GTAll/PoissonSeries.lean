import GTAll.PrescribedRows
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Distributions.Poisson

namespace GTAll.ERCenter

open MeasureTheory ProbabilityTheory GTAll.Rows
open scoped Nat NNReal

noncomputable def term (g : ℕ → ℝ) (n : ℕ) (x : ℝ) := g n*(x^n/n.factorial)
noncomputable def series (g : ℕ → ℝ) (x : ℝ) := ∑' n,term g n x
noncomputable def response (g : ℕ → ℝ) (x : ℝ) := Real.exp (-x)*series g x

private theorem term_bound {g : ℕ → ℝ} {C : ℝ} (hg : ∀ n,|g n|≤C)
    (x B : ℝ) (hb : |x|≤B) (n : ℕ) : ‖term g n x‖ ≤ C*(B^n/n.factorial) := by
  simp only [term,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg n.factorial : (0:ℝ) ≤ n.factorial)]
  exact mul_le_mul (hg _) (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hb n)
    (Nat.cast_nonneg _)) (by positivity) ((abs_nonneg (g n)).trans (hg n))

theorem series_summable {g : ℕ → ℝ} {C : ℝ} (hg : ∀ n,|g n|≤C) (x : ℝ) :
    Summable (fun n => term g n x) :=
  Summable.of_norm_bounded _ ((Real.summable_pow_div_factorial |x|).mul_left C)
    (term_bound hg x |x| le_rfl)

theorem poisson_series_deriv {g : ℕ → ℝ} {C : ℝ} (hg : ∀ n,|g n|≤C) (x : ℝ) :
    HasDerivAt (series g) (series (fun n => g (n+1)) x) x := by
  let B := |x|+1
  let dterm : ℕ → ℝ → ℝ
    | 0 => fun _ => 0
    | n+1 => term (fun k => g (k+1)) n
  let major : ℕ → ℝ
    | 0 => 0
    | n+1 => C*(B^n/n.factorial)
  have hm : Summable major := (summable_nat_add_iff 1).mp ((Real.summable_pow_div_factorial B).mul_left C)
  have der (n : ℕ) (y : ℝ) : HasDerivAt (term g n) (dterm n y) y := by
    cases n with
    | zero => change HasDerivAt (fun z : ℝ => g 0*(z^0/(0:ℕ).factorial)) 0 y
              simpa using hasDerivAt_const y (g 0)
    | succ n =>
      have h := ((((hasDerivAt_pow (n+1) y).div_const ((n+1).factorial:ℝ))).const_mul (g (n+1)))
      convert h using 1
      simp only [dterm,term,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.add_sub_cancel]
      field_simp; ring
  have inside : x∈Set.Ioo (-B) B := by dsimp [B]; constructor <;> linarith [le_abs_self x,neg_abs_le x]
  have control (n : ℕ) (y : ℝ) (hy : y∈Set.Ioo (-B) B) : ‖dterm n y‖≤major n := by
    have ab := abs_le.mpr ⟨hy.1.le,hy.2.le⟩
    cases n with
    | zero => simp [dterm,major]
    | succ n => exact term_bound (fun j => hg (j+1)) y B ab n
  have d := hasDerivAt_tsum_of_isPreconnected hm isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => der n y) control inside (series_summable hg x) inside
  have sd : Summable (fun n => dterm n x) :=
    .of_norm_bounded _ hm (fun n => control n x inside)
  have eq : (∑' n,dterm n x)=series (fun n => g (n+1)) x := by
    rw [sd.tsum_eq_zero_add]; simp [dterm,series]
  rwa [eq] at d

theorem response_deriv {g : ℕ → ℝ} {C : ℝ} (hg : ∀ n,|g n|≤C) (x : ℝ) :
    HasDerivAt (response g) (response (delta g) x) x := by
  have hh := (((hasDerivAt_id x).neg.exp).mul (poisson_series_deriv hg x))
  have diff : series (delta g) x=series (fun n => g (n+1)) x-series g x := by
    unfold series
    rw [← (series_summable (fun j => hg (j+1)) x).tsum_sub (series_summable hg x)]
    congr 1; funext n; simp only [term,delta]; ring
  convert hh using 1
  simp only [response,diff,id,neg_one_mul,mul_neg,mul_one]
  ring

theorem response_zero (g : ℕ → ℝ) : response g 0=g 0 := by
  have h : ∀ n : ℕ, n≠0 → term g n 0=0 := by intro n hn; simp [term,zero_pow hn]
  unfold response series
  rw [tsum_eq_single 0 h]; simp [term]

theorem response_poisson (g : ℕ → ℝ) (x : ℝ≥0) :
    response g x = ∑' n,poissonPMFReal x n*g n := by
  unfold response series
  rw [← tsum_mul_left]; congr 1; funext n; unfold term poissonPMFReal; ring

end GTAll.ERCenter
