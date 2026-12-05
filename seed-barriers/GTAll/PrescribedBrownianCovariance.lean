import GTAll.PrescribedWindowCenteredOrdinary
import Mathlib.Probability.Integration

namespace GTAll.Clocks
open MeasureTheory Finset ProbabilityTheory Filter Set

private theorem diagonal_integral {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
    [∀ i,MeasurableSpace (Ω i)] (ν : ∀ i,Measure (Ω i)) [∀ i,IsProbabilityMeasure (ν i)]
    (X Y : ∀ i,Ω i → ℝ) (xm : ∀ i,Measurable (X i)) (ym : ∀ i,Measurable (Y i))
    (xl : ∀ i,MemLp (X i) 2 (ν i)) (yl : ∀ i,MemLp (Y i) 2 (ν i))
    (zero : ∀ i,∫ x,X i x ∂ν i=0) :
    (∫ w,(∑ i,X i (w i))*(∑ j,Y j (w j)) ∂Measure.pi ν)=∑ i,∫ x,X i x*Y i x ∂ν i := by
  let P := Measure.pi ν
  have proj i := coordinate_law ν i
  have ind : iIndepFun (fun i : I => Function.eval i) P := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (proj i).aemeasurable)).mpr
    simp only [fun i => (proj i).map_eq]; exact Measure.map_id
  have pair (i j : I) : Integrable (fun w => X i (w i)*Y j (w j)) P :=
    ((xl i).comp_measurePreserving (proj i)).integrable_mul ((yl j).comp_measurePreserving (proj j))
  have off {i j : I} (h : i≠j) : (∫ w,X i (w i)*Y j (w j) ∂P)=0 := by
    have cheap := ((ind.indepFun h).comp (xm i) (ym j)).integral_mul_of_integrable
      (((xl i).comp_measurePreserving (proj i)).integrable one_le_two)
      (((yl j).comp_measurePreserving (proj j)).integrable one_le_two)
    have left : (∫ w,X i (w i) ∂P)=0 := by
      rw [←zero i,←(proj i).map_eq,integral_map (proj i).aemeasurable (xm i).aestronglyMeasurable]
    exact cheap.trans (by change (∫ w,X i (w i) ∂P)*_=0; rw [left,zero_mul])
  simp_rw [sum_mul,mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => pair i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => pair i j),sum_eq_single i]
  · rw [←(proj i).map_eq,integral_map (proj i).aemeasurable ((xm i).mul (ym i)).aestronglyMeasurable]
  · intro j _ ne
    exact off ne.symm
  · simp

private theorem row_cross (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] {u v : ℝ} (uv : u≤v) :
    let P := clockRowLaw j ν
    let X := ordinaryLoss j u
    let Y := ordinaryLoss j v
    let a := ordinaryMean j ν u
    let b := ordinaryMean j ν v
    (∫ w,(X w-a)*(Y w-b) ∂P)=a*(j-b) := by
  intro P X Y a b
  have xi := (ordinary_mean_bounds j ν u).1
  have yi := (ordinary_mean_bounds j ν v).1
  have product (w) : X w*Y w=X w*(j:ℝ) := by
    have m := (ordinary_loss_path (l:=u) (r:=v) j w).1 uv
    by_cases hit : firstOrdinaryHit j u w
    · by_cases after : firstOrdinaryHit j v w
      · simp [X,Y,ordinaryLoss,hit,after]
      · simp [ordinaryLoss,hit,after] at m
        simp [X,Y,ordinaryLoss,hit,after,m]
    · simp [X,ordinaryLoss,hit]
  have identity (w) : (X w-a)*(Y w-b)=X w*((j:ℝ)-b)-a*Y w+a*b := by
    nlinarith only [product w]
  simp_rw [identity]
  have lin : Integrable (fun w => X w*((j:ℝ)-b)-a*Y w) P := (xi.mul_const _).sub (yi.const_mul _)
  rw [integral_add lin (integrable_const (a*b)),
    integral_sub (xi.mul_const _) (yi.const_mul _),integral_mul_const,integral_const_mul,integral_const]
  simp only [measureReal_univ_eq_one,one_smul]
  change a*(j-b)-a*b+a*b=_
  ring

/-- Exact two-time covariance of the physical centered leading field, on the
same original stub clocks and threshold array for both times. -/
theorem physical_ordinary_cross_moment {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n)) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (u v : ℝ) :
    (∫ w,ordinaryField j S ν u w*ordinaryField j S ν v w ∂Measure.pi (fun i => clockRowLaw (j i) ν))=
      ∑ i,if i∈S then 0 else ordinaryMean (j i) ν (min u v)*(j i-ordinaryMean (j i) ν (max u v)) := by
  let D (s : ℝ) (i : Fin n) (w : (Fin (j i) → ℝ) × ℕ) := if i∈S then (0:ℝ) else ordinaryLoss (j i) s w-ordinaryMean (j i) ν s
  have meas s i : Measurable (D s i) := by
    by_cases h : i∈S
    · simp [D,h]
    · simpa [D,h] using (ordinary_loss_measurable (j i) s).sub_const (ordinaryMean (j i) ν s)
  have lp s i : MemLp (D s i) 2 (clockRowLaw (j i) ν) := by
    by_cases h : i∈S
    · simp [D,h]
    · have bound : MemLp (ordinaryLoss (j i) s) 2 (clockRowLaw (j i) ν) := by
        apply MemLp.of_bound (ordinary_loss_measurable _ _).aestronglyMeasurable (j i:ℝ)
        exact .of_forall (fun w => by unfold ordinaryLoss; split <;> simp)
      simpa [D,h] using bound.sub (memLp_const (ordinaryMean (j i) ν s))
  have zero s i : (∫ w,D s i w ∂clockRowLaw (j i) ν)=0 := by
    by_cases h : i∈S
    · simp [D,h]
    · simp [D,h,ordinaryMean,integral_sub (ordinary_mean_bounds (j i) ν s).1 (integrable_const _)]
  have eq := diagonal_integral (fun i => clockRowLaw (j i) ν) (D u) (D v) (meas u) (meas v) (lp u) (lp v) (zero u)
  apply eq.trans
  apply sum_congr rfl
  intro i _
  by_cases h : i∈S
  · simp [D,h]
  · rcases le_total u v with uv|vu
    · simpa only [D,h,if_false,min_eq_left uv,max_eq_right uv] using row_cross (j i) ν uv
    · simpa only [D,h,if_false,min_eq_right vu,max_eq_left vu,mul_comm] using row_cross (j i) ν vu

/-- The exact two-time formula in the compact-clock argument, in terms of
the physical first-hit probabilities, with no independent recoupling. -/
theorem physical_ordinary_covariance_formula {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n))
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {u v : ℝ} (un : 0≤u) (vn : 0≤v) :
    let p i (t : ℝ) := ν.real {1}*(1-Real.exp (-(j i:ℝ)*t))
    (∫ w,ordinaryField j S ν u w*ordinaryField j S ν v w ∂Measure.pi (fun i => clockRowLaw (j i) ν))=
      ∑ i∈univ \ S,(j i:ℝ)^2*(p i (min u v)-p i u*p i v) := by
  intro p
  have m (i : Fin n) {t : ℝ} (tn : 0≤t) : ordinaryMean (j i) ν t=p i t*j i := by
    have h := GTAll.ClockMargins.clock_time_hit tn
    have eq := ordinary_mean_at_exposure (j i) ν h.1.1 h.1.2
    rw [h.2] at eq
    rw [eq]
    dsimp [p,hitProb]
    rw [sub_sub_cancel,←Real.exp_nat_mul]; ring_nf
  rw [physical_ordinary_cross_moment,show (Finset.univ : Finset (Fin n)) \ S=Finset.univ.filter (fun i => i∉S) by ext i; simp,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases seed : i∈S
  · simp [seed]
  · simp only [seed,if_false,not_false_eq_true,if_true]
    rcases le_total u v with uv|vu
    · rw [min_eq_left uv,max_eq_right uv,m i un,m i vn]; ring
    · rw [min_eq_right vu,max_eq_left vu,m i vn,m i un]; ring

end GTAll.Clocks
