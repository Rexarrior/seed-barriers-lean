import GTAll.PrescribedPhysicalMeshCrossing
namespace GTAll.Prescribed
open Finset Set MeasureTheory ProbabilityTheory Real

/-- Brownian scaling on every finite deterministic mesh, derived from its
independent Gaussian increment laws. The variance list can include zeros
and the same random path is sampled at all scaled times. -/
theorem scaled_brownian_joint_mesh {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t)) (m : ℕ)
    (law : ∀ v : Fin m → NNReal,
      P.map (fun ω (i : Fin m) => B (∑ k : Fin m, (if k ≤ i then (v k:ℝ) else 0)) ω)=
      (Measure.pi (fun k => gaussianReal 0 (v k))).map
        (fun z (i : Fin m) => ∑ k : Fin m, (if k ≤ i then z k else 0))) (a : NNReal) (ap : 0<a) (v : Fin m → NNReal) :
    let t (i : Fin m) := ∑ k : Fin m, (if k ≤ i then (v k:ℝ) else 0)
    P.map (fun ω (i : Fin m) => (a:ℝ)⁻¹ * B ((a:ℝ)^2*t i) ω)=P.map (fun ω (i : Fin m) => B (t i) ω) := by
  intro t
  let w (i : Fin m) := a^2*v i
  let G (v : Fin m → NNReal) := Measure.pi (fun i => gaussianReal 0 (v i))
  let X (z : Fin m → ℝ) (i : Fin m) := ∑ k : Fin m, (if k ≤ i then z k else 0)
  let D (z : Fin m → ℝ) (i : Fin m) := (a:ℝ)⁻¹*z i
  have am : (a:ℝ)≠0 := ne_of_gt (show 0<(a:ℝ) by exact_mod_cast ap)
  have xm : Measurable X := measurable_pi_lambda _ (fun i => Finset.measurable_sum _ (fun k _ => by
    by_cases h : k ≤ i <;> simp only [h,if_true,if_false] <;> first | exact measurable_pi_apply k | exact measurable_const))
  have dm : Measurable D := measurable_pi_lambda _ (fun i => (measurable_pi_apply i).const_mul _)
  have scal (i : Fin m) : MeasurePreserving (fun x : ℝ => (a:ℝ)⁻¹*x) (gaussianReal 0 (w i)) (gaussianReal 0 (v i)) := by
    refine ⟨measurable_id.const_mul _,?_⟩
    rw [gaussianReal_map_const_mul,mul_zero]
    apply congrArg (gaussianReal 0)
    apply NNReal.eq
    change ((a:ℝ)⁻¹)^2*((a:ℝ)^2*v i)=(v i:ℝ)
    field_simp
  have prod : (G w).map D=G v := (measurePreserving_pi (fun i => gaussianReal 0 (w i)) (fun i => gaussianReal 0 (v i)) scal).map_eq
  have commute : D ∘ X = X ∘ D := by
    funext z i
    dsimp only [D,X,Function.comp_apply]
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    by_cases h : k ≤ i <;> simp [h]
  have clock (i : Fin m) : (∑ k : Fin m, (if k ≤ i then (w k:ℝ) else 0))=(a:ℝ)^2*t i := by
    dsimp only [t]
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    by_cases h : k ≤ i <;> simp [h,w]
  let Y (ω : Ω) (i : Fin m) := B ((a:ℝ)^2*t i) ω
  have ym : Measurable Y := measurable_pi_lambda _ (fun _ => bm _)
  have yw : P.map Y=(G w).map X := by simpa only [clock] using law w
  change P.map (D ∘ Y)=_
  rw [←Measure.map_map dm ym,yw,Measure.map_map dm xm,commute,←Measure.map_map xm dm,prod]
  exact (law v).symm
end GTAll.Prescribed
