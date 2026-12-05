import GTAll.PrescribedSequentialBrownianScaling
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Data.Finset.Sort
namespace GTAll.Prescribed
open MeasureTheory ProbabilityTheory Finset Set

private theorem increments_of_ordered_times {m : ℕ} (t : Fin m → NNReal) (mono : Monotone t) :
    ∃ v : Fin m → NNReal,∀ i,(∑ k : Fin m, (if k ≤ i then (v k:ℝ) else 0))=(t i:ℝ) := by
  induction m with
  | zero => exact ⟨fun i => i.elim0,fun i => i.elim0⟩
  | succ m ih =>
    let u (i : Fin m) := t i.succ-t 0
    have um : Monotone u := fun i j h => tsub_le_tsub_right (mono (Fin.succ_le_succ_iff.mpr h)) _
    obtain ⟨v,sum⟩ := ih u um
    refine ⟨Fin.cons (t 0) v,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Fin.sum_univ_succ]
    · rw [Fin.sum_univ_succ]
      simp only [Fin.zero_le,if_true,Fin.cons_zero,Fin.cons_succ,Fin.succ_le_succ_iff,sum]
      change (t 0:ℝ)+(↑(t j.succ-t 0):ℝ)=(t j.succ:ℝ)
      rw [NNReal.coe_sub (mono (Fin.zero_le _))]; ring

/-- Brownian scaling for the full law of the coordinate process on the
cylinder sigma-algebra of nonnegative times. Finite marginal equality
is derived from the independent Gaussian increments and the same path. -/
theorem original_brownian_scaling_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t))
    (law : ∀ (m : ℕ) (v : Fin m → NNReal),
      P.map (fun ω (i : Fin m) => B (∑ k : Fin m, (if k ≤ i then (v k:ℝ) else 0)) ω)=
      (Measure.pi (fun k => gaussianReal 0 (v k))).map
        (fun z (i : Fin m) => ∑ k : Fin m, (if k ≤ i then z k else 0))) (a : NNReal) (ap : 0<a) :
    P.map (fun ω (t : NNReal) => (a:ℝ)⁻¹*B ((a:ℝ)^2*t) ω)=P.map (fun ω (t : NNReal) => B t ω) := by
  classical
  let X (ω : Ω) (t : NNReal) := (a:ℝ)⁻¹*B ((a:ℝ)^2*t) ω
  let Y (ω : Ω) (t : NNReal) := B t ω
  have xm : Measurable X := measurable_pi_lambda _ (fun t => (bm _).const_mul _)
  have ym : Measurable Y := measurable_pi_lambda _ (fun t => bm _)
  let M (s : Finset NNReal) := P.map (fun ω (t : s) => B t.val ω)
  letI (s : Finset NNReal) : IsProbabilityMeasure (M s) :=
    isProbabilityMeasure_map (measurable_pi_lambda _ (fun t => bm _)).aemeasurable
  have yproj : IsProjectiveLimit (P.map Y) M := by
    intro s
    rw [Measure.map_map (Finset.measurable_restrict _) ym]
    rfl
  refine IsProjectiveLimit.unique (P:=M) ?_ yproj
  intro s
  rw [Measure.map_map (Finset.measurable_restrict _) xm]
  let e := s.orderIsoOfFin rfl
  let τ (i : Fin s.card) := (e i).val
  obtain ⟨v,times⟩ := increments_of_ordered_times τ (fun _ _ h => e.monotone h)
  have finite := scaled_brownian_joint_mesh P B bm s.card (law s.card) a ap v
  dsimp only at finite
  simp_rw [times] at finite
  let back (z : Fin s.card → ℝ) (t : s) := z (e.symm t)
  have backm : Measurable back := measurable_pi_lambda _ (fun t => measurable_pi_apply _)
  have sx : Measurable (fun ω (i : Fin s.card) => (a:ℝ)⁻¹*B ((a:ℝ)^2*τ i) ω) :=
    measurable_pi_lambda _ (fun _ => (bm _).const_mul _)
  have sy : Measurable (fun ω (i : Fin s.card) => B (τ i) ω) := measurable_pi_lambda _ (fun _ => bm _)
  have mapped := congrArg (Measure.map back) finite
  rw [Measure.map_map backm sx,Measure.map_map backm sy] at mapped
  simpa only [M,X,back,τ,Function.comp_def,Finset.restrict_def,e.apply_symm_apply] using mapped
end GTAll.Prescribed
