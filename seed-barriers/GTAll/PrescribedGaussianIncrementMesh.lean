import GTAll.ReferenceFilteredWeakLimit
import GTAll.ReferenceWeightedFactors
namespace GTAll.Prescribed
open MeasureTheory ProbabilityTheory Finset Real

/-- Characteristic functional of a vector constructed from independent
Gaussian increments on the indicated finite mesh. Zero-length steps
are Dirac increments under exactly the same product-measure definition. -/
theorem finite_gaussian_increment_projection {m : ℕ} (v : Fin m → NNReal) (w : Fin m → ℝ) :
    let μ := Measure.pi (fun k => gaussianReal 0 (v k))
    let T (x : Fin m → ℝ) (i : Fin m) := ∑ k : Fin m, (if k ≤ i then x k else 0)
    let W (k : Fin m) := ∑ i : Fin m, (if k ≤ i then w i else 0)
    (∫ x,Complex.exp (((∑ i,w i*T x i:ℝ):ℂ)*Complex.I) ∂μ)=
      Complex.exp (-((∑ k,(v k:ℝ)*(W k)^2:ℝ):ℂ)/2) := by
  classical
  intro μ T W
  let f (k : Fin m) (y : ℝ) := Complex.exp ((W k:ℂ)*y*Complex.I)
  have decompose (x : Fin m → ℝ) : (∑ i,w i*T x i)=∑ k,W k*x k := by
    dsimp only [T,W]
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro i _
    split_ifs <;> ring
  have factor (x : Fin m → ℝ) : Complex.exp (((∑ i,w i*T x i:ℝ):ℂ)*Complex.I)=∏ k,f k (x k) := by
    rw [decompose,←Complex.exp_sum]
    simp only [f,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
  have row (k : Fin m) : (∫ y,f k y ∂gaussianReal 0 (v k))=
      Complex.exp (-(((v k:ℝ)*(W k)^2:ℝ):ℂ)/2) := by
    change (∫ y : ℝ,Complex.exp ((W k:ℂ)*y*Complex.I) ∂gaussianReal 0 (v k))=_
    rw [←charFun_apply_real,charFun_gaussianReal]
    congr 1
    push_cast
    ring
  have fac {I : Type} [Fintype I] {E : I → Type} [∀ i,MeasurableSpace (E i)] (P : ∀ i,Measure (E i)) [∀ i,IsProbabilityMeasure (P i)] (g : ∀ i,E i → ℂ) :
      (∫ s,∏ i,g i (s i) ∂Measure.pi P)=∏ i,∫ x,g i x ∂P i := by
    letI (i : I) : MeasureSpace (E i) := ⟨P i⟩
    letI (i : I) : SigmaFinite (volume : Measure (E i)) := by change SigmaFinite (P i); infer_instance
    exact integral_fintype_prod_eq_prod I g
  simp_rw [factor]
  rw [show μ=Measure.pi (fun k => gaussianReal 0 (v k)) from rfl,fac (E:=fun _ : Fin m => ℝ)]
  simp_rw [row]
  rw [←Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,←Finset.sum_div,←Finset.sum_neg_distrib]

/-- Shared increments of two mesh values have total mass exactly the
earlier physical time. This identifies the covariance form of the real
Gaussian mesh, including equal observations and observation at zero. -/
theorem gaussian_mesh_variance_minimum {m : ℕ} (v : Fin m → NNReal) (w : Fin m → ℝ) :
    let t (i : Fin m) := ∑ k : Fin m, (if k ≤ i then (v k:ℝ) else 0)
    let W (k : Fin m) := ∑ i : Fin m, (if k ≤ i then w i else 0)
    (∑ k,(v k:ℝ)*(W k)^2)=∑ i,∑ j,w i*w j*min (t i) (t j) := by
  classical
  intro t W
  have mono : Monotone t := by
    intro i j ij
    apply sum_le_sum
    intro k _
    by_cases ki : k ≤ i
    · simp only [if_pos ki,if_pos (ki.trans ij),le_refl]
    · simp only [if_neg ki]; split_ifs <;> positivity
  have meet (i j : Fin m) : min (t i) (t j)=∑ k : Fin m, (if k ≤ i ∧ k ≤ j then (v k:ℝ) else 0) := by
    rw [←mono.map_min]
    simp only [t,le_min_iff]
  simp_rw [meet,mul_sum]
  change (∑ k,(v k:ℝ)*(W k)^2)=_
  conv_rhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm (f:=fun i k => ∑ j,w i*w j*(if k ≤ i ∧ k ≤ j then (v k:ℝ) else 0))]
  apply sum_congr rfl
  intro k _
  simp only [W,pow_two,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split_ifs <;> (simp_all; try ring)
end GTAll.Prescribed
