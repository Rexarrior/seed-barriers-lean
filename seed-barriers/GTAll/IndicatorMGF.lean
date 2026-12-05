import GTAll.BernsteinProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false

namespace GTAll.Endpoints
open Real Set MeasureTheory

private noncomputable def mix (p x : ℝ) := 1-p+p*Real.exp x
private noncomputable def success (p x : ℝ) := p*Real.exp x/mix p x

private theorem mix_pos {p : ℝ} (hp : p∈Icc 0 1) (x : ℝ) : 0<mix p x := by
  by_cases hd : p=0
  · simp [hd,mix]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp.2) (mul_pos (lt_of_le_of_ne hp.1 (Ne.symm hd)) (Real.exp_pos _))

private theorem mix_deriv (p x : ℝ) : HasDerivAt (mix p) (p*Real.exp x) x :=
  (hasDerivAt_const x (1-p)).add ((Real.hasDerivAt_exp x).const_mul p) |>.congr_deriv (zero_add _)

private theorem success_deriv {p : ℝ} (hp : p∈Icc 0 1) (x : ℝ) :
    HasDerivAt (success p) (success p x*(1-success p x)) x := by
  have h := ((Real.hasDerivAt_exp x).const_mul p).div (mix_deriv p x) (mix_pos hp x).ne'
  convert h using 1; unfold success; field_simp [(mix_pos hp x).ne']; ring

/-- The centered Bernoulli log-MGF is bounded by θ²/8, uniformly over
    the entire unit interval of success probabilities including 0 and 1. -/
theorem indicator_mgf {p t : ℝ} (hp : p∈Icc 0 1) (ht : 0≤t) :
    (1-p)*Real.exp (t*(0-p))+p*Real.exp (t*(1-p))≤Real.exp (t^2/8) := by
  let G := fun x => success p x-x/4
  let F := fun x => Real.log (mix p x)-p*x-x^2/8
  have dG (x) : HasDerivAt G (success p x*(1-success p x)-1/4) x := by
    simpa [G] using (success_deriv hp x).sub ((hasDerivAt_id x).div_const 4)
  have monoG : Antitone G := antitone_of_deriv_nonpos (fun x => (dG x).differentiableAt) (fun x => by
    rw [(dG x).deriv]; nlinarith [sq_nonneg (success p x-1/2)])
  have G0 : G 0=p := by simp [G,success,mix]
  have dF (x) : HasDerivAt F (success p x-p-x/4) x := by
    have a := (mix_deriv p x).log (mix_pos hp x).ne'
    have b := (hasDerivAt_id x).const_mul p
    have c := ((hasDerivAt_id x).pow 2).div_const 8
    convert (a.sub b).sub c using 1; simp [F,success]; ring
  have monoF : AntitoneOn F (Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x _ => (dF x).continuousAt.continuousWithinAt) (fun x _ => (dF x).differentiableAt.differentiableWithinAt) (fun x hx => by
      have x0 : 0≤x := interior_subset hx
      have g := monoG x0
      rw [G0] at g; change success p x-x/4≤p at g
      rw [(dF x).deriv]; linarith)
  have f := monoF (show (0:ℝ)∈Ici 0 from Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have f0 : F 0=0 := by simp [F,mix]
  rw [f0] at f; change Real.log (mix p t)-p*t-t^2/8≤0 at f
  have id : (1-p)*Real.exp (t*(0-p))+p*Real.exp (t*(1-p))=Real.exp (Real.log (mix p t)-p*t) := by
    rw [Real.exp_sub,Real.exp_log (mix_pos hp t),show t*(0-p)= -(p*t) by ring,Real.exp_neg,
        show t*(1-p)=t-p*t by ring,Real.exp_sub]; unfold mix; ring
  rw [id]; exact Real.exp_le_exp.mpr (by linarith)

end GTAll.Endpoints
