import GTAll.PrescribedSingleJumpContinuum
import GTAll.PrescribedFourthEndpointEnergy
import GTAll.PrescribedWindowOrdinarySupremum
namespace GTAll.Clocks
open MeasureTheory ProbabilityTheory Filter Topology Finset GTAll.Path Set
/-- Fourth moment of the genuine first-hit field on each closed original-clock
cell, holding for every fixed seed set under the iid clock-row product law. -/
theorem ordinary_clock_fourth_supremum {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n))
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {d l r : ℝ}
    (cap : ∀ i,(j i:ℝ)≤2*d) (thin : ν.real {1}*d≤1) (ln : 0≤l) (lr : l≤r) :
    let P := Measure.pi (fun i => clockRowLaw (j i) ν)
    let X (i : Fin n) (ω : ∀ v,(Fin (j v) → ℝ) × ℕ) (t : Time l r) := if i∈S then 0 else
      ordinaryLoss (j i) t.val (ω i)-ordinaryLoss (j i) l (ω i)
    Measurable (fun ω => ⨆ t,|centered X P ω t|) ∧
    Integrable (fun ω => (⨆ t,|centered X P ω t|)^4) P ∧
    (∫ ω,(⨆ t,|centered X P ω t|)^4 ∂P)≤192*(32*n*d^4*(r-l)+(8*n*d^2*(r-l))^2) := by
  classical
  intro P X
  let f (i : Fin n) (w : (Fin (j i) → ℝ) × ℕ) (t : Time l r) :=
    if i∈S then 0 else ordinaryLoss (j i) t.val w-ordinaryLoss (j i) l w
  have fm i : Measurable (f i) := by
    apply measurable_pi_lambda
    intro t
    by_cases mem : i∈S
    · simp [f,mem]
    · simpa only [f,mem,if_false] using (ordinary_loss_measurable (j i) t.val).sub (ordinary_loss_measurable (j i) l)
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
        ((ordinary_loss_path (l:=l) (r:=r) _ (ω i)).1 (show a.val≤b.val from ab)) _
  have rc i ω t : ContinuousWithinAt (X i ω) (Ici t) t := by
    by_cases s : i∈S
    · simpa only [X,s,if_true] using (continuousWithinAt_const (b:=(0:ℝ)) (s:=Ici t) (x:=t))
    · simpa only [X,s,if_false] using ((ordinary_loss_path (l:=l) (r:=r) _ (ω i)).2 t).sub
          (continuousWithinAt_const (b:=ordinaryLoss _ l (ω i)))
  have lp i : MemLp (fun ω => X i ω (finish lr)) 4 P := by
    apply MemLp.of_bound ((measurable_pi_apply _).comp (xm i)).aestronglyMeasurable (j i:ℝ)
    apply Eventually.of_forall
    intro ω
    have low := (zero i ω) ▸ (mono i ω (show start lr≤finish lr from lr))
    change ‖X i ω (finish lr)‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg low]
    by_cases seed : i∈S
    · simp [X,seed]
    · simp only [X,seed,if_false,ordinaryLoss]
      split_ifs <;> linarith only [Nat.cast_nonneg (α:=ℝ) (j i)]
  have bound i : (∫ ω,(X i ω (finish lr))^2 ∂P)≤8*d^2*(r-l) := by
    by_cases s : i∈S
    · simpa [X,s] using mul_nonneg (show 0≤8*d^2 by positivity) (sub_nonneg.mpr lr)
    · have pay := (ordinary_increment_second_moment (j i) ν ln lr).2
      let G w := (ordinaryLoss (j i) r w-ordinaryLoss (j i) l w)^2
      have mg : Measurable G := ((ordinary_loss_measurable _ r).sub (ordinary_loss_measurable _ l)).pow_const 2
      have roll : (∫ ω,G (ω i) ∂P)=∫ w,G w ∂clockRowLaw (j i) ν := by
        rw [←(proj i).map_eq,integral_map (proj i).aemeasurable mg.aestronglyMeasurable]
      simp only [X,s,if_false,GTAll.Path.finish]
      change (∫ ω,G (ω i) ∂P)≤_
      rw [roll]
      have cube := pow_le_pow_left₀ (Nat.cast_nonneg (j i):0≤(j i:ℝ)) (cap i) 3
      have above := mul_le_mul_of_nonneg_left cube (measureReal_nonneg (μ:=ν) (s:={1}))
      have coef : ν.real {1}*(j i:ℝ)^3 ≤ 8*d^2 := by
        apply above.trans
        calc _ = (8*d^2)*(ν.real {1}*d) := by ring
             _ ≤ _ := mul_le_of_le_one_right (by positivity) thin
      exact pay.trans (mul_le_mul_of_nonneg_right coef (sub_nonneg.mpr lr))
  have value (i : Fin n) (ω) (t : Time l r) : X i ω t=0 ∨ X i ω t=(j i:ℝ) := by
    by_cases seed : i∈S
    · left; simp only [X,seed,if_true]
    · have non : 0≤X i ω t := (zero i ω) ▸ mono i ω (show start lr≤t from t.property.1)
      simp only [X,seed,if_false,ordinaryLoss] at non ⊢
      split_ifs at * <;> first | left; linarith only [non,(Nat.cast_nonneg (j i) : (0:ℝ)≤j i)] | right; linarith only [non,(Nat.cast_nonneg (j i) : (0:ℝ)≤j i)]
  have dv (i : Fin n) (ω) (t : Time l r) : X i ω t=0 ∨ X i ω t=X i ω (finish lr) := by
    rcases value i ω t with z|a
    · exact Or.inl z
    rcases value i ω (finish lr) with z|b
    · have nn := (zero i ω) ▸ mono i ω (show start lr≤t from t.property.1)
      exact Or.inl (le_antisymm ((mono i ω t.property.2).trans_eq z) nn)
    · exact Or.inr (a.trans b.symm)
  obtain ⟨meas,integ,four⟩ := single_jump_paths_fourth lr X xm xi zero mono rc dv lp
  let Y (i : Fin n) ω := X i ω (finish lr)
  have energy := independent_endpoint_energy Y (fun i => (measurable_pi_apply (finish lr)).comp (xm i))
    (xi.comp (fun _ => Function.eval (finish lr)) (fun _ => measurable_pi_apply _)) lp
  have diagonal (i : Fin n) : (∫ ω,(Y i ω)^4 ∂P)≤(2*d)^2*(8*d^2*(r-l)) := by
    have coeff := pow_le_pow_left₀ (Nat.cast_nonneg (j i):0≤(j i:ℝ)) (cap i) 2
    have li := (lp i).mono_exponent (by norm_num : (2:ENNReal)≤4)
    have point (ω) : (Y i ω)^4≤(2*d)^2*(Y i ω)^2 := by
      rcases value i ω (finish lr) with z|v
      · change Y i ω=0 at z
        simp only [z,zero_pow (by decide : 4≠0),zero_pow (by decide : 2≠0),mul_zero,le_refl]
      · change Y i ω=(j i:ℝ) at v
        rw [v]
        exact (show (j i:ℝ)^4=(j i:ℝ)^2*(j i:ℝ)^2 by ring).trans_le
          (mul_le_mul_of_nonneg_right coeff (sq_nonneg _))
    have result := integral_mono (integral_fourth (lp i)) (li.integrable_sq.const_mul ((2*d)^2)) point
    rw [integral_const_mul] at result
    exact result.trans (mul_le_mul_of_nonneg_left (bound i) (sq_nonneg _))
  have fast := sum_le_sum (s:=univ) (fun i _ => bound i)
  have slow := sum_le_sum (s:=univ) (fun i _ => diagonal i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at fast slow
  have first : (∑ i,∫ ω,(Y i ω)^2 ∂P)≤8*n*d^2*(r-l) := fast.trans_eq (by ring)
  have second : (∑ i,∫ ω,(Y i ω)^4 ∂P)≤32*n*d^4*(r-l) := slow.trans_eq (by ring)
  have nn : 0≤∑ i,∫ ω,(Y i ω)^2 ∂P := sum_nonneg (fun i _ => integral_nonneg (fun _ => sq_nonneg _))
  exact ⟨meas,integ,four.trans (mul_le_mul_of_nonneg_left (energy.trans
    (add_le_add second (pow_le_pow_left₀ nn first 2))) (by norm_num))⟩
end GTAll.Clocks
