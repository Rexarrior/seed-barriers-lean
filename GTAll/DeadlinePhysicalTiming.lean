import GTAll.DeadlineInitialBranch

namespace GTAll.Service
open Finset MeasureTheory ProbabilityTheory GTAll.Clocks Real
open Classical

private theorem calendar_head_tail {n h : ℕ} (j : Fin (n+1)) (A : Finset (Fin n))
    (tail : CalendarBranch n h) (x : Fin (n+1) → ℝ) (k : ℕ) :
    let plan := CalendarBranch.step j A tail
    let xs := activeShift A (x j) (fun i => x (j.succAbove i))
    (∑ i : Fin (h+1),if i.val<k+1 then plan.standardGaps x i/(plan.queues i:ℝ) else 0)=
      x j+∑ i : Fin h,if i.val<k then tail.standardGaps xs i/(tail.queues i:ℝ) else 0 := by
  dsimp only
  rw [Fin.sum_univ_succ]
  simp only [CalendarBranch.standardGaps,CalendarBranch.queues,Fin.cons_zero,Fin.cons_succ,
    Fin.val_zero,Nat.zero_lt_succ,if_true,Nat.cast_add,Nat.cast_one,Fin.val_succ,Nat.succ_lt_succ_iff]
  rw [mul_comm ((A.card:ℝ)+1),mul_div_cancel_right₀ _ (by positivity)]

/-- The elapsed time of the first k visits on an exact physical branch
is the sum of its first k unit innovations divided by their own queue sizes. -/
theorem calendar_partial_time {V : Type*} {n h : ℕ} (s : CalendarBranch n h) (e : Fin n ↪ V)
    (x : Fin n → ℝ) (t : ℝ) (k : ℕ) :
    (((visitCalendar s e x t).take k).map Prod.snd).getLastD t =
      t+∑ i : Fin h,if i.val<k then s.standardGaps x i/(s.queues i:ℝ) else 0 := by
  induction s generalizing t k with
  | stop => simp [visitCalendar]
  | step j A tail ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [calendar_head_tail]
      simp only [visitCalendar,List.take_succ_cons,List.map_cons,List.getLastD_cons]
      rw [ih]; ring

local instance (priority := 2000) deadlineTimingFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- Nominal-time deviation bound for a fixed number of initial services
of the original graph scheduler, conditional only on an admissible
discrete winner history at fixed edges. The numerical input is the
paper's positive queue minimum, absolute uniform error and inverse
square budget. -/
theorem physical_conditional_endpoint {C : Type*} [DecidableEq C] {n h : ℕ}
    (M : Model (Fin n) C) (g : Geometry M) (b : Edges (Fin n))
    (order : List (C × Fin n)) (seeded : ∀ a∈order,M.component a.2=some a.1)
    (nod : M.deadline=none) (plan : CalendarBranch n h)
    (fits : fitsCalendar M b plan (Function.Embedding.refl _) (initial order ∅))
    (k : ℕ) (ψ : Fin h → ℝ) {a m U e : ℝ}
    (mp : 0<m) (vp : 0<U) (ep : 0<e) (lower : ∀ i,m≤ψ i)
    (err : ∀ i,|(plan.queues i:ℝ)-ψ i|≤a) (slack : 2*a≤m) (an : 0≤a)
    (budget : (∑ i∈univ.filter (fun i : Fin h => i.val<k),((ψ i)⁻¹)^2)≤U) :
    let hit := univ.filter (fun i : Fin h => i.val<k)
    let time (d : Fin n → ℝ) := (((bundles (withDelay M d) ∅ ∅ b h (initial order ∅)).take k).map
      (fun q => q.source.time)).getLastD 0
    (cond (clockProduct n) plan.occurs).real {d | e+2*a*U≤|time d-(∑ i∈hit,(ψ i)⁻¹)|}≤
      2*exp (-min (e^2/(8*(4*U))) (e/(4*(2/m)))) := by
  let hit := univ.filter (fun i : Fin h => i.val<k)
  let R := cond (clockProduct n) plan.occurs
  have mem : ∀ᵐ d ∂R,d∈plan.occurs := by
    apply ae_iff.mpr
    exact (cond_apply (show MeasurableSet plan.occurs from calendar_rect_measurable plan _ (fun _ => MeasurableSet.univ)) _ _).trans
      (by simp [Set.inter_def])
  apply le_trans _ (conditional_nominal_endpoint plan hit ψ mp vp ep lower err slack budget an)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
  filter_upwards [mem] with d hd
  have eq := original_initial_branch M g b order seeded nod plan fits d hd
  have clock := calendar_partial_time plan (Function.Embedding.refl (Fin n)) d 0 k
  rw [←eq,←List.map_take,List.map_map] at clock
  simp only [zero_add,←sum_filter] at clock
  intro hx
  change e+2*a*U≤|_-(∑ i∈hit,(ψ i)⁻¹)| at hx ⊢
  change (((bundles (withDelay M d) ∅ ∅ b h (initial order ∅)).take k).map (fun q => q.source.time)).getLastD 0=
    ∑ i∈hit,plan.standardGaps d i/(plan.queues i:ℝ) at clock
  rwa [←clock]


end GTAll.Service
