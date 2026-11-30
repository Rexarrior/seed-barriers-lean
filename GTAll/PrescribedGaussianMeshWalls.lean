import GTAll.PrescribedGaussianIncrementMesh
namespace GTAll.Prescribed
open Finset Set MeasureTheory ProbabilityTheory

/-- The marginal at each mesh time has exactly the sum of the prior
increment variances. In particular a repeated observation and a
zero-time deterministic observation are both permitted. -/
theorem gaussian_cumulative_mesh_law {m : ℕ} (v : Fin m → NNReal) (i : Fin m) :
    let Q := Measure.pi (fun k => gaussianReal 0 (v k))
    let X (z : Fin m → ℝ) := ∑ k : Fin m,if k ≤ i then z k else 0
    let u := ∑ k : Fin m,if k ≤ i then v k else 0
    Q.map X=gaussianReal 0 u := by
  classical
  intro Q X u
  have xm : Measurable X := Finset.measurable_sum _ (fun k _ => by
    by_cases ki : k ≤ i <;> simp only [ki,if_true,if_false] <;> first | exact measurable_pi_apply k | exact measurable_const)
  apply Measure.ext_of_charFun
  funext θ
  let w (l : Fin m) := if l=i then θ else 0
  let T (z : Fin m → ℝ) (l : Fin m) := ∑ k : Fin m,if k≤l then z k else 0
  have sumT (z : Fin m → ℝ) : (∑ l,w l*T z l)=θ*X z := by simp [w,ite_mul,X,T]
  have sumW k : (∑ l : Fin m,if k≤l then w l else 0)=(if k ≤ i then θ else 0) := by
    have e (l : Fin m) : (if k≤l then w l else 0)=(if l=i then (if k ≤ i then θ else 0) else 0) := by
      by_cases li : l=i
      · subst l; simp [w]
      · simp [w,li]
    simp only [e,sum_ite_eq',Finset.mem_univ,if_true]
  have variance : (∑ k : Fin m,(v k:ℝ)*(if k ≤ i then θ else 0)^2)=(u:ℝ)*θ^2 := by
    simp only [u,NNReal.coe_sum,sum_mul]
    apply sum_congr rfl
    intro k _
    split_ifs <;> simp
  have chars := finite_gaussian_increment_projection v w
  change (∫ z,Complex.exp (((∑ l,w l*T z l:ℝ):ℂ)*Complex.I) ∂Q)=_ at chars
  simp_rw [sumT,sumW,variance] at chars
  rw [charFun_apply_real,integral_map xm.aemeasurable
    (show Continuous (fun x : ℝ => Complex.exp ((θ:ℂ)*x*Complex.I)) by fun_prop).aestronglyMeasurable,charFun_gaussianReal]
  simp only [Complex.ofReal_mul] at chars
  apply chars.trans
  congr 1
  push_cast
  ring

/-- Positive mesh-time Gaussian coordinates are atomless. A zero-time
coordinate has no atom at any nonzero threshold. -/
theorem gaussian_cumulative_mesh_wall {m : ℕ} (v : Fin m → NNReal) (i : Fin m) (h : ℝ)
    (avoid : (∑ k : Fin m,if k ≤ i then v k else 0)=0 → h≠0) :
    (Measure.pi (fun k => gaussianReal 0 (v k))) {z | (∑ k : Fin m,if k ≤ i then z k else 0)=h}=0 := by
  classical
  let X (z : Fin m → ℝ) := ∑ k : Fin m,if k ≤ i then z k else 0
  let u := ∑ k : Fin m,if k ≤ i then v k else 0
  have xm : Measurable X := Finset.measurable_sum _ (fun k _ => by
    by_cases ki : k ≤ i <;> simp only [ki,if_true,if_false] <;> first | exact measurable_pi_apply k | exact measurable_const)
  change (Measure.pi (fun k => gaussianReal 0 (v k))) (X ⁻¹' {h})=0
  rw [←Measure.map_apply xm (measurableSet_singleton h),gaussian_cumulative_mesh_law]
  by_cases zero : u=0
  · change gaussianReal 0 u {h}=0
    rw [zero,gaussianReal_zero_var]
    simp [Measure.dirac_apply',measurableSet_singleton,Ne.symm (avoid zero)]
  · exact gaussianReal_absolutelyContinuous (0:ℝ) zero (measure_singleton h)
end GTAll.Prescribed
