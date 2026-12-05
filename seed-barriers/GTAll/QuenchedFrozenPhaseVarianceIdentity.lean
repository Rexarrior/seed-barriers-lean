import GTAll.QuenchedPhaseVarianceIntegral
namespace GTAll.Service
open Finset MeasureTheory GTAll.Revealment

/-- Exact squared-distance decomposition on the same unobserved edge cube
used for the article's Fourier variance, for any frozen numerical clock. -/
theorem original_cube_phase_variance_identity {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (hp : ∀ i,0<p i ∧ p i<1) (f : Bits I → ℂ) (z : ℂ) :
    let Q := cube p hp
    (∫ b,‖f b-z‖^2 ∂Q)=varianceC p f+‖(∫ b,f b ∂Q)-z‖^2 := by
  intro Q
  let m := ∫ b,f b ∂Q
  let drift (b : Bits I) := 2*(m.re-z.re)*((f b).re-m.re)+2*(m.im-z.im)*((f b).im-m.im)
  have expand (b) : ‖f b-z‖^2=‖f b-m‖^2+‖m-z‖^2+drift b := by
    simp only [drift,norm_coordinates,Complex.sub_re,Complex.sub_im]
    ring
  have means : (∫ b,(f b).re ∂Q)=m.re ∧ (∫ b,(f b).im ∂Q)=m.im :=
    ⟨integral_re (show Integrable f Q from Integrable.of_finite),integral_im (show Integrable f Q from Integrable.of_finite)⟩
  have zero : (∫ b,drift b ∂Q)=0 := by
    simp only [drift,integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,
      integral_sub Integrable.of_finite Integrable.of_finite,integral_const,measureReal_univ_eq_one,one_smul,means.1,means.2,
      sub_self,mul_zero,add_zero]
  have eq : varianceC p f=∫ b,‖f b-m‖^2 ∂Q := by
    rw [varianceC,complex_mean_cube p hp,←cube_integral p hp]
  simp_rw [expand]
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_add Integrable.of_finite Integrable.of_finite,
    integral_const,measureReal_univ_eq_one,one_smul,zero,add_zero,eq]
end GTAll.Service
