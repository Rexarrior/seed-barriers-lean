import GTAll.PrescribedWindowResidualIncrement

namespace GTAll.Clocks
open MeasureTheory ProbabilityTheory Filter Topology Finset GTAll.Path Set

/-- Second inequality in eq:pw-loss on the true product of original stub
clocks and independent thresholds, conditional on an arbitrary fixed set
of seed identities. The supremum ranges over the entire closed real-time
interval and includes both endpoints. -/
theorem residual_clock_loss_supremum {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n))
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {d l r : ℝ}
    (cap : ∀ i,(j i:ℝ)≤2*d) (dn : 0≤d) (ln : 0≤l) (lr : l≤r) :
    let P := Measure.pi (fun i => clockRowLaw (j i) ν)
    let X (i : Fin n) (ω : ∀ v,(Fin (j v) → ℝ) × ℕ) (t : Time l r) := if i∈S then 0 else
      residualLoss (j i) t.val (ω i)-residualLoss (j i) l (ω i)
    Measurable (fun ω => ⨆ t,|centered X P ω t|) ∧
    Integrable (fun ω => (⨆ t,|centered X P ω t|)^2) P ∧
    (∫ ω,(⨆ t,|centered X P ω t|)^2 ∂P)≤1024*n*(d+d^4*r)*(r-l) := by
  classical
  intro P X
  let f (i : Fin n) (w : (Fin (j i) → ℝ) × ℕ) (t : Time l r) :=
    if i∈S then 0 else residualLoss (j i) t.val w-residualLoss (j i) l w
  have fm i : Measurable (f i) := by
    apply measurable_pi_lambda
    intro t
    by_cases mem : i∈S
    · simp [f,mem]
    · simpa only [f,mem,if_false] using (residual_loss_measurable (j i) t.val).sub (residual_loss_measurable (j i) l)
  have proj i := coordinate_law (fun i => clockRowLaw (j i) ν) i
  have ind : iIndepFun (fun i : Fin n => Function.eval i) P := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (proj i).aemeasurable)).mpr
    simp only [fun i => (proj i).map_eq]; exact Measure.map_id
  have xi : iIndepFun X P := ind.comp f fm
  have xm i : Measurable (X i) := (fm i).comp (proj i).measurable
  have zero i ω : X i ω (start lr)=0 := by simp [X,GTAll.Path.start]
  have mono i ω : Monotone (X i ω) := by
    intro a b ab
    by_cases s : i∈S
    · simp [X,s]
    · simpa only [X,s,if_false] using sub_le_sub_right
        ((residual_loss_path (l:=l) (r:=r) _ (ω i)).1 (show a.val≤b.val from ab)) _
  have rc i ω t : ContinuousWithinAt (X i ω) (Ici t) t := by
    by_cases s : i∈S
    · simpa only [X,s,if_true] using (continuousWithinAt_const (b:=(0:ℝ)) (s:=Ici t) (x:=t))
    · simpa only [X,s,if_false] using ((residual_loss_path (l:=l) (r:=r) _ (ω i)).2 t).sub
          (continuousWithinAt_const (b:=residualLoss _ l (ω i)))
  have lp i : MemLp (fun ω => X i ω (finish lr)) 2 P := by
    apply MemLp.of_bound ((measurable_pi_apply _).comp (xm i)).aestronglyMeasurable (j i:ℝ)
    apply Eventually.of_forall
    intro ω
    have low := (zero i ω) ▸ (mono i ω (show start lr≤finish lr from lr))
    change ‖X i ω (finish lr)‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg low]
    by_cases seed : i∈S
    · simp [X,seed]
    · simp only [X,seed,if_false,GTAll.Path.finish]
      exact (sub_le_self _ (residual_range _ _ _ (count_le_degree l (ω i).1)).1).trans
        (residual_range _ _ _ (count_le_degree r (ω i).1)).2
  have bound i : (∫ ω,(X i ω (finish lr))^2 ∂P)≤64*(d+d^4*r)*(r-l) := by
    by_cases s : i∈S
    · simpa [X,s] using mul_nonneg (show 0≤64*(d+d^4*r) by have := ln.trans lr; positivity) (sub_nonneg.mpr lr)
    · have pay := residual_increment_second_moment (j i) ν ln lr
      let G w := (residualLoss (j i) r w-residualLoss (j i) l w)^2
      have mg : Measurable G := ((residual_loss_measurable _ r).sub (residual_loss_measurable _ l)).pow_const 2
      have roll : (∫ ω,G (ω i) ∂P)=∫ w,G w ∂clockRowLaw (j i) ν := by
        rw [←(proj i).map_eq,integral_map (proj i).aemeasurable mg.aestronglyMeasurable]
      simp only [X,s,if_false,GTAll.Path.finish]
      change (∫ ω,G (ω i) ∂P)≤_
      rw [roll]
      have rn := ln.trans lr
      have fourth := pow_le_pow_left₀ (Nat.cast_nonneg (j i):0≤(j i:ℝ)) (cap i) 4
      have mulr := mul_le_mul_of_nonneg_right fourth rn
      have coef : 2*(j i:ℝ)+4*(j i:ℝ)^4*r≤64*(d+d^4*r) := by
        nlinarith only [mulr,cap i,dn]
      exact pay.trans (mul_le_mul_of_nonneg_right coef (sub_nonneg.mpr lr))
  obtain ⟨meas,integ,maximum⟩ := monotone_paths lr X xm xi zero mono rc lp
  refine ⟨meas,integ,maximum.trans ?_⟩
  have sum := sum_le_sum (s:=univ) (fun i _ => bound i)
  have total := mul_le_mul_of_nonneg_left sum (by norm_num : 0≤(16:ℝ))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using total.trans_eq
    (by simp [sum_const, nsmul_eq_mul]; ring)

end GTAll.Clocks
