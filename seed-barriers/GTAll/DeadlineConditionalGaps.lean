import GTAll.DeadlineRaceBranch
import GTAll.DeadlineClockTail
import Mathlib.Probability.ConditionalProbability

namespace GTAll.Clocks
open Finset MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
open Classical

noncomputable def CalendarBranch.standardGaps {n h : ℕ} :
    CalendarBranch n h → (Fin n → ℝ) → Fin h → ℝ
  | .stop _,_ => Fin.elim0
  | .step j A next,w => Fin.cons (((A.card:ℝ)+1)*w j)
      (next.standardGaps (activeShift A (w j) (fun i => w (j.succAbove i))))

def CalendarBranch.occurs {n h : ℕ} (s : CalendarBranch n h) := s.rect (fun _ => Set.univ)

theorem calendar_gaps_measurable {n h : ℕ} (s : CalendarBranch n h) : Measurable s.standardGaps := by
  induction s with
  | stop => exact measurable_of_subsingleton_codomain _
  | @step n h j A next ih =>
    have mf : Measurable (fun w : Fin (n+1) → ℝ => activeShift A (w j) (fun i => w (j.succAbove i))) := by
      apply measurable_pi_lambda; intro i
      by_cases mem : i∈A <;> simp only [activeShift,mem,if_true,if_false] <;> fun_prop
    apply measurable_pi_lambda; intro i; refine Fin.cases ?_ (fun v => ?_) i
    · exact measurable_const.mul (measurable_pi_apply j)
    · exact (measurable_pi_apply v).comp (ih.comp mf)

private theorem rect_criterion {n h : ℕ} (s : CalendarBranch n h) (D : Fin h → Set ℝ) (w : Fin n → ℝ) :
    w∈s.rect D ↔ w∈s.occurs ∧ ∀ i,s.standardGaps w i∈D i := by
  induction s with
  | stop => simp [CalendarBranch.rect,CalendarBranch.occurs]
  | step j A next ih =>
    simp only [CalendarBranch.occurs,CalendarBranch.rect,Set.mem_setOf_eq,Set.mem_univ,true_and,
      CalendarBranch.standardGaps,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
    rw [ih]; simp only [CalendarBranch.occurs]; tauto

/-- After conditioning on a sequence of winners and births specified
without clock durations, all standardized gaps remain jointly independent
unit exponentials. The conclusion holds for all measurable timing events. -/
theorem calendar_conditional_gaps {n h : ℕ} (s : CalendarBranch n h) :
    (cond (clockProduct n) s.occurs).map s.standardGaps=clockProduct h := by
  have measured : MeasurableSet s.occurs := calendar_rect_measurable s (fun _ => univ) (fun _ => MeasurableSet.univ)
  have pm : clockProduct n s.occurs=s.weight := by
    simpa [CalendarBranch.occurs] using calendar_branch_rectangle s (fun _ => univ) (fun _ => MeasurableSet.univ)
  have nz : s.weight≠0 := by
    clear measured pm
    induction s with
    | stop => exact one_ne_zero
    | step j A _ ih => exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' ih
  have nt : s.weight≠⊤ := pm ▸ measure_ne_top _ _
  symm
  apply Measure.pi_eq
  intro D md
  have box : MeasurableSet (Set.univ.pi D) := MeasurableSet.univ_pi md
  have ev : s.occurs ∩ (s.standardGaps ⁻¹' Set.univ.pi D)=s.rect D := by
    ext w; rw [rect_criterion]; simp [Set.mem_pi]
  rw [Measure.map_apply (calendar_gaps_measurable s) box,cond_apply measured,ev,
    calendar_branch_rectangle s D md,pm,←mul_assoc,ENNReal.inv_mul_cancel nz nt,one_mul]

/-- Clock fluctuations for every fixed admissible branch, with no
conditioning on numerical durations. The input is the original labelled
duration vector, not a newly sampled waiting tape. -/
theorem calendar_endpoint_fluctuation {n h : ℕ} (s : CalendarBranch n h) (w : Fin h → ℝ)
    {B V e : ℝ} (bp : 0<B) (vp : 0<V) (ep : 0<e) (maxw : ∀ i,|w i|≤B)
    (sq : (∑ i,(w i)^2)≤V) :
    (cond (clockProduct n) s.occurs).real {x | e≤|∑ i,w i*(s.standardGaps x i-1)|}≤
      2*exp (-min (e^2/(8*V)) (e/(4*B))) := by
  let D := {y : Fin h → ℝ | e≤|∑ i,w i*(y i-1)|}
  have md : MeasurableSet D := measurableSet_le measurable_const (by fun_prop)
  change (cond (clockProduct n) s.occurs).real (s.standardGaps ⁻¹' D)≤_
  rw [←map_measureReal_apply (calendar_gaps_measurable s) md,calendar_conditional_gaps]
  exact weighted_clock_tail w bp vp ep maxw sq

end GTAll.Clocks
