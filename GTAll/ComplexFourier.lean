import GTAll.FourierBands
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace GTAll.Revealment

open MeasureTheory Finset
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def meanC (p : ι → ℝ) (f : Bits ι → ℂ) : ℂ :=
  ⟨expect p (fun b => (f b).re),expect p (fun b => (f b).im)⟩

noncomputable def projection (p : ι → ℝ) (j : ℕ) (f : Bits ι → ℂ) (x : Bits ι) : ℂ :=
  ⟨synthesis p (layerCoefficients p j (fun b => (f b).re)) x,
   synthesis p (layerCoefficients p j (fun b => (f b).im)) x⟩

noncomputable def varianceC (p : ι → ℝ) (f : Bits ι → ℂ) :=
  expect p (fun b => ‖f b-meanC p f‖^2)

noncomputable def dirichlet (p : ι → ℝ) (f : Bits ι → ℂ) :=
  ∑ i,p i*(1-p i)*expect p (fun x => ‖f (Function.update x i true)-f (Function.update x i false)‖^2)

theorem norm_coordinates (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring

omit [IsProbabilityMeasure μ] in
theorem memLp_coordinates {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun v => (f v).re) 2 μ ∧ MemLp (fun v => (f v).im) 2 μ :=
  ⟨(Complex.reCLM.lipschitz.comp_memLp (by rfl) hf),(Complex.imCLM.lipschitz.comp_memLp (by rfl) hf)⟩

theorem expect_add (p : ι → ℝ) (f h : Bits ι → ℝ) :
    expect p (fun b => f b+h b)=expect p f+expect p h := by simp [expect,mul_add,sum_add_distrib]

theorem projection_norm (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) (j : ℕ) (f : Bits ι → ℂ) :
    expect p (fun b => ‖projection p j f b‖^2)=
      layerWeight p j (fun b => (f b).re)+layerWeight p j (fun b => (f b).im) := by
  simp_rw [norm_coordinates]
  rw [expect_add]
  congr 1 <;> simpa only [projection,layerWeight,sq] using parseval_pair p hp _ _

theorem complex_energy (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) (z : Bits ι → ℂ) :
    dirichlet p z=(∑ i,expect p (fun b => (gradient p i (fun x => (z x).re) b)^2))+
      ∑ i,expect p (fun b => (gradient p i (fun x => (z x).im) b)^2) := by
  unfold dirichlet
  rw [←sum_add_distrib]
  apply sum_congr rfl; intro i _
  simp only [norm_coordinates,Complex.sub_re,Complex.sub_im,gradient,mul_pow,Real.sq_sqrt
    (mul_nonneg (hp i).1.le (sub_nonneg.mpr (hp i).2.le)),expect,mul_add,sum_add_distrib,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro b _ <;> ring

theorem variance_split (p : ι → ℝ) (f : Bits ι → ℂ) :
    varianceC p f =
      expect p (fun b => ((f b).re-expect p (fun x => (f x).re))^2)+
      expect p (fun b => ((f b).im-expect p (fun x => (f x).im))^2) := by
  simp only [varianceC,norm_coordinates,Complex.sub_re,Complex.sub_im,meanC,expect_add]

omit [IsProbabilityMeasure μ] in
/-- Joint second moment of a private complex observable. -/
theorem joint_norm (p : ι → ℝ) (F : Bits ι → Ω → ℂ) (hf : ∀ b,MemLp (F b) 2 μ) :
    joint p μ (fun b v => ‖F b v‖^2)=joint p μ (fun b v => (F b v).re^2)+
      joint p μ (fun b v => (F b v).im^2) := by
  have eq (b : Bits ι) : (∫ v,‖F b v‖^2 ∂μ)=
      (∫ v,(F b v).re^2 ∂μ)+∫ v,(F b v).im^2 ∂μ := by
    simp_rw [norm_coordinates]
    exact integral_add (memLp_coordinates (hf b)).1.integrable_sq (memLp_coordinates (hf b)).2.integrable_sq
  simp only [joint,eq,expect_add]

theorem joint_center_le (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1)
    (F : Bits ι → Ω → ℝ) (hf : ∀ b,MemLp (F b) 2 μ) :
    joint p μ (fun b v => (F b v-joint p μ F)^2)≤joint p μ (fun b v => (F b v)^2) := by
  let m := joint p μ F
  have unit := expectation_one p hp
  change (∑ b,mass p b*1)=1 at unit
  simp only [mul_one] at unit
  have eq (b : Bits ι) : (∫ v,(F b v-m)^2 ∂μ)=
      (∫ v,(F b v)^2 ∂μ)-2*m*(∫ v,F b v ∂μ)+m^2 := by
    have lin := ((hf b).integrable one_le_two).const_mul (2*m)
    have diff : Integrable (fun v => (F b v)^2-2*m*F b v) μ := (hf b).integrable_sq.sub lin
    simp_rw [show ∀ x : ℝ,(x-m)^2=x^2-2*m*x+m^2 by intro; ring]
    rw [integral_add diff (integrable_const _),integral_sub (hf b).integrable_sq lin,integral_const_mul,integral_const]; simp
  change expect p (fun b => ∫ v,(F b v-m)^2 ∂μ)≤_
  simp only [eq,joint,expect,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,←sum_mul,unit,one_mul]
  have iden : (∑ b,mass p b*(2*m*∫ v,F b v ∂μ))=2*m*m := by
    change _=2*m*∑ b,mass p b*∫ v,F b v ∂μ
    rw [mul_sum]; apply sum_congr rfl; intro b _; ring
  rw [iden]; nlinarith only [sq_nonneg m]

end GTAll.Revealment
