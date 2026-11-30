import GTAll.AnnealedPhysicalRankDistribution
import GTAll.ReferenceCharacteristicLimit
import GTAll.ClockMean
import Mathlib.MeasureTheory.Integral.Pi

namespace GTAll.GaussianLimit
open Finset MeasureTheory ProbabilityTheory Filter Topology

noncomputable def weightedBernoulli {I : Type*} [Fintype I] (b : I → Measure Bool) (a : I → ℝ) (s : I → Bool) : ℝ :=
  ∑ i,((if s i then 1 else 0)-(b i).real {true})*a i

/-- Exact finite characteristic function of weighted heterogeneous marks,
allowing signed weights and degenerate probabilities. -/
theorem weighted_bernoulli_factors {I : Type*} [Fintype I] (b : I → Measure Bool)
    [∀ i,IsProbabilityMeasure (b i)] (a : I → ℝ) (t : ℝ) :
    let p i := (b i).real {true}
    charFun ((Measure.pi b).map (weightedBernoulli b a)) t =
      ∏ i,((1-(p i:ℂ))*Complex.exp (((-p i*(a i*t):ℝ):ℂ)*Complex.I)+
        (p i:ℂ)*Complex.exp ((((1-p i)*(a i*t):ℝ):ℂ)*Complex.I)) := by
  intro p
  let f (i : I) (x : Bool) := Complex.exp (((((if x then 1 else 0)-p i)*(a i*t):ℝ):ℂ)*Complex.I)
  have row (i) : (∫ x,f i x ∂b i)=
      (1-(p i:ℂ))*Complex.exp (((-p i*(a i*t):ℝ):ℂ)*Complex.I)+(p i:ℂ)*Complex.exp ((((1-p i)*(a i*t):ℝ):ℂ)*Complex.I) := by
    have no : (b i).real {false}=1-p i := by
      rw [show ({false}:Set Bool)=({true}:Set Bool)ᶜ by ext x; cases x <;> simp,
        measureReal_compl MeasurableSet.of_discrete,measureReal_univ_eq_one]
    rw [integral_fintype _ Integrable.of_finite,Fintype.sum_bool]
    simp [f,no,p,Complex.real_smul,add_comm]
  have each (s : I → Bool) : Complex.exp ((t:ℂ)*weightedBernoulli b a s*Complex.I)=∏ i,f i (s i) := by
    rw [←Complex.exp_sum]
    apply congrArg Complex.exp
    simp only [weightedBernoulli,Complex.ofReal_sum,mul_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    dsimp only [f,p]
    push_cast
    ring
  rw [charFun_apply_real,integral_map (measurable_of_countable _).aemeasurable
    (show Continuous (fun x : ℝ => Complex.exp ((t:ℂ)*x*Complex.I)) from
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable]
  simp_rw [each]
  have fac {E : I → Type} [∀ i,MeasurableSpace (E i)] (P : ∀ i,Measure (E i)) [∀ i,IsProbabilityMeasure (P i)] (g : ∀ i,E i → ℂ) :
      (∫ s,∏ i,g i (s i) ∂Measure.pi P)=∏ i,∫ x,g i x ∂P i := by
    letI (i : I) : MeasureSpace (E i) := ⟨P i⟩
    letI (i : I) : SigmaFinite (volume : Measure (E i)) := by change SigmaFinite (P i); infer_instance
    exact integral_fintype_prod_eq_prod I g
  have fact := fac (E:=fun _ => Bool) b f
  simpa only [row] using fact

/-- The true law of a finite triangular array has the Gaussian limiting
transform once its normalized largest weight vanishes and its actual
heterogeneous variance sum converges. -/
theorem weighted_array_characteristic (I : ℕ → Type*) [∀ n,Fintype (I n)] (b : ∀ n,I n → Measure Bool)
    [∀ n i,IsProbabilityMeasure (b n i)] (a : ∀ n,I n → ℝ) (m : ℕ → ℝ) (v : ℝ)
    (size : ∀ n i,|a n i|≤m n) (small : Tendsto m atTop (𝓝 0))
    (var : Tendsto (fun n => ∑ i,(b n i).real {true}*(1-(b n i).real {true})*(a n i)^2) atTop (𝓝 v))
    (t : ℝ) : Tendsto (fun n => charFun ((Measure.pi (b n)).map (weightedBernoulli (b n) (a n))) t)
      atTop (𝓝 (Complex.exp (-((v*t^2:ℝ):ℂ)/2))) := by
  let p n (i : I n) := (b n i).real {true}
  have lim := GTAll.ERCenter.reference_characteristic_limit I p (fun n i => a n i*t) (fun n => m n*|t|)
    (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_le_one)
    (fun n i => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (size n i) (abs_nonneg _))
    (by simpa only [zero_mul] using small.mul_const |t|)
    (show Tendsto (fun n => ∑ i,p n i*(1-p n i)*(a n i*t)^2) atTop (𝓝 (v*t^2)) by
      simpa only [mul_pow,←mul_assoc,←sum_mul,p] using var.mul_const (t^2))
  simpa only [weighted_bernoulli_factors,p] using lim

end GTAll.GaussianLimit
