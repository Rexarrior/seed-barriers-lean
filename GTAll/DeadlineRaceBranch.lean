import GTAll.DeadlineActiveRace
import GTAll.StandardGaps

namespace GTAll.Clocks
open Finset MeasureTheory ProbabilityTheory Set Real
set_option maxHeartbeats 800000
open scoped ENNReal
open Classical

/-- A fixed discrete history identifies at each stage its winning label
and the set of already-active rivals. Indices of remaining labels retain
their relative order. Newly activated labels use their unrevealed
original durations. -/
inductive CalendarBranch : ℕ → ℕ → Type where
  | stop (n : ℕ) : CalendarBranch n 0
  | step {n h : ℕ} (j : Fin (n+1)) (active : Finset (Fin n)) (later : CalendarBranch n h) :
      CalendarBranch (n+1) (h+1)

noncomputable def CalendarBranch.weight {n h : ℕ} : CalendarBranch n h → ℝ≥0∞
  | .stop _ => 1
  | .step _ A next => ENNReal.ofReal (((A.card:ℝ)+1)⁻¹)*next.weight

def CalendarBranch.queues {n h : ℕ} : CalendarBranch n h → Fin h → ℕ
  | .stop _ => Fin.elim0
  | .step _ A later => Fin.cons (A.card+1) later.queues

noncomputable def CalendarBranch.rect {n h : ℕ} : CalendarBranch n h → (Fin h → Set ℝ) → Set (Fin n → ℝ)
  | .stop _, _ => univ
  | .step j A next, D => {w | ((A.card:ℝ)+1)*w j∈D 0 ∧ (∀ i∈A,w j<w (j.succAbove i)) ∧
      activeShift A (w j) (fun i => w (j.succAbove i)) ∈ next.rect (fun i => D i.succ)}

theorem calendar_rect_measurable {n h : ℕ} (s : CalendarBranch n h) (D : Fin h → Set ℝ)
    (md : ∀ i,MeasurableSet (D i)) : MeasurableSet (s.rect D) := by
  induction s with
  | stop => exact MeasurableSet.univ
  | @step n h j A next ih =>
    let F (w : Fin (n+1) → ℝ) := activeShift A (w j) (fun i => w (j.succAbove i))
    have mf : Measurable F := by
      apply measurable_pi_lambda; intro i
      by_cases mem : i∈A <;> simp only [F,activeShift,mem,if_neg,if_true,if_false] <;> fun_prop
    have eq : (CalendarBranch.step j A next).rect D=
        (fun w => ((A.card:ℝ)+1)*w j) ⁻¹' D 0 ∩ ((⋂ i∈A,{w | w j<w (j.succAbove i)}) ∩
        F ⁻¹' next.rect (fun i => D i.succ)) := by ext w; simp [CalendarBranch.rect,F]
    rw [eq]
    apply MeasurableSet.inter ((md 0).preimage (measurable_const.mul (measurable_pi_apply j)))
    apply MeasurableSet.inter _ (mf (ih (fun i : Fin h => D i.succ) (fun i => md i.succ)))
    exact
      MeasurableSet.iInter (fun i : Fin n => MeasurableSet.iInter (fun _ : i∈A =>
           measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply (j.succAbove i))))

/-- Rectangle law of all standardized physical gaps on a prescribed
history with arbitrary active sets, including inactive labels which may
join later. Conditioning on the winner addresses carries their actual
product weight. -/
theorem calendar_branch_rectangle {n h : ℕ} (s : CalendarBranch n h) (D : Fin h → Set ℝ)
    (md : ∀ i,MeasurableSet (D i)) :
    clockProduct n (s.rect D)=s.weight*∏ i,lifetime (D i) := by
  induction s with
  | stop => simp [CalendarBranch.rect,CalendarBranch.weight]
  | @step n h j A next ih =>
    let q := (A.card:ℝ)+1
    let A₀ := (fun t : ℝ => q*t) ⁻¹' D 0
    let B := next.rect (fun i => D i.succ)
    let H := {w : ℝ × (Fin n → ℝ) | w.1∈A₀ ∧ (∀ i∈A,w.1<w.2 i) ∧ activeShift A w.1 w.2∈B}
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j
    have eq : (CalendarBranch.step j A next).rect D=e ⁻¹' H := rfl
    have split := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => lifetime) j).measure_preimage_emb e.measurableEmbedding H
    have norm : expMeasure q A₀=lifetime (D 0) := by
      exact ((standard_gap A.card).measure_preimage (md 0).nullMeasurableSet)
    change clockProduct (n+1) ((CalendarBranch.step j A next).rect D)=_
    rw [eq]; change (Measure.pi (fun _ : Fin (n+1) => lifetime)) (e ⁻¹' H)=_
    rw [split]
    have race := active_race_event A A₀ B ((md 0).preimage (measurable_const.mul measurable_id))
      (calendar_rect_measurable next _ (fun i => md i.succ))
    change (lifetime.prod (clockProduct n)) H=_
    change (lifetime.prod (clockProduct n)) H=ENNReal.ofReal q⁻¹*expMeasure q A₀*clockProduct n B at race
    rw [race,norm,show clockProduct n B=next.weight*∏ i : Fin h,lifetime (D i.succ) from ih (fun i : Fin h => D i.succ) (fun i => md i.succ),
      Fin.prod_univ_succ]; dsimp [CalendarBranch.weight,q]; ac_rfl

end GTAll.Clocks
