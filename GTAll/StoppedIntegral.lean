import GTAll.JumpIntegral

namespace GTAll.ClockQueue

open MeasureTheory Set
variable {E : Type*}

noncomputable def jumpWeight (time : E → ℝ) (u : ℝ) (p : List (E × E)) :=
  (p.map (fun e => if time e.2≤u then Real.exp (2*time e.2) else 0)).sum

private theorem pre_cons (time : E → ℝ) (b : ℝ) (a : E × E) (p : List (E × E)) (u : ℝ) :
    2*Real.exp (2*u)*(b-2*ringsBefore time (a::p) u)=
      2*Real.exp (2*u)*(b-2*ringsBefore time p u)-2*(if time a.2<u then 2*Real.exp (2*u) else 0) := by
  by_cases hit : time a.2<u <;> simp [ringsBefore,hit]
  ring

private theorem pre_integrable (time : E → ℝ) (b t : ℝ) (p : List (E × E)) :
    IntervalIntegrable (fun s => 2*Real.exp (2*s)*(b-2*ringsBefore time p s)) volume 0 t := by
  induction p with
  | nil => simpa [ringsBefore] using (show Continuous (fun s : ℝ => 2*Real.exp (2*s)*b) by fun_prop).intervalIntegrable 0 t
  | cons a p ih =>
    simp_rw [pre_cons]
    exact ih.sub ((weight_integrable (time a.2) t).const_mul 2)

/-- Pathwise integration by parts at every nonnegative evaluation time including
    a partner stamp. The integrand uses the left counting process and the first
    term uses the right count, as required at the stopped terminal jump. -/
theorem stopped_integration_by_parts (time : E → ℝ) (b : ℝ) (p : List (E × E))
    (positive : ∀ e∈p,0≤time e.2) {t : ℝ} (ht : 0≤t) :
    Real.exp (2*t)*(b-2*ringsBy time p t)-b=
    (∫ s in (0:ℝ)..t,2*Real.exp (2*s)*(b-2*ringsBefore time p s))-2*jumpWeight time t p := by
  induction p with
  | nil =>
    simp only [ringsBy,ringsBefore,jumpWeight,List.filter_nil,List.length_nil,Nat.cast_zero,mul_zero,sub_zero,List.map_nil,List.sum_nil]
    rw [intervalIntegral.integral_mul_const,exp_weight_integral]; simp; ring
  | cons a p ih =>
    have prev := ih (fun e he => positive e (List.mem_cons_of_mem _ he))
    simp_rw [pre_cons]
    rw [intervalIntegral.integral_sub (pre_integrable time b t p) ((weight_integrable (time a.2) t).const_mul 2),
      intervalIntegral.integral_const_mul,jump_weight_integral (positive a List.mem_cons_self) ht]
    by_cases hit : time a.2≤t
    · have next : ringsBy time (a::p) t=ringsBy time p t+1 := by simp [ringsBy,hit]
      rw [next]; simp [jumpWeight,hit] at prev ⊢; linarith
    · have next : ringsBy time (a::p) t=ringsBy time p t := by simp [ringsBy,hit]
      simpa [next,jumpWeight,hit] using prev

end GTAll.ClockQueue
