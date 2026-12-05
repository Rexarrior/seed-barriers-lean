import GTAll.FirstHitActualPredictableBracket
import GTAll.FirstHitIndependentProducts
namespace GTAll.Clocks
open MeasureTheory Set Finset Real
open Classical

theorem square_of_orthogonal_sum {Ω ι : Type*} [m : MeasurableSpace Ω] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Filtration NNReal m)
    (X A : ι → NNReal → Ω → ℝ) (S : Finset ι)
    (sq : ∀ i∈S,Martingale (fun t w => (X i t w)^2-A i t w) f P)
    (cross : ∀ i∈S,∀ k∈S,i≠k → Martingale (fun t w => X i t w*X k t w) f P) :
    Martingale (fun t w => (∑ i∈S,X i t w)^2-∑ i∈S,A i t w) f P := by
  induction S using Finset.induction_on with
  | empty => simpa using martingale_zero ℝ f P
  | @insert i S notMem ih =>
    have prev := ih (fun k hk => sq k (mem_insert_of_mem hk))
      (fun k hk l hl => cross k (mem_insert_of_mem hk) l (mem_insert_of_mem hl))
    have diag := sq i (mem_insert_self i S)
    have mix (T : Finset ι) (sub : T⊆S) : Martingale (fun t w => ∑ k∈T,X i t w*X k t w) f P := by
      induction T using Finset.induction_on with
      | empty => simpa using martingale_zero ℝ f P
      | @insert k T kn rec =>
        have ks := sub (mem_insert_self k T)
        have mk := cross i (mem_insert_self i S) k (mem_insert_of_mem ks) (fun eq => notMem (eq.symm ▸ ks))
        simpa only [sum_insert kn,Pi.add_apply] using mk.add (rec (fun l hl => sub (mem_insert_of_mem hl)))
    convert (diag.add prev).add ((mix S (fun _ h => h)).smul 2) using 1
    funext t w
    simp only [sum_insert notMem,Pi.add_apply,Pi.smul_apply,smul_eq_mul,←mul_sum]
    ring

theorem original_joint_first_hit_bracket {n : ℕ} (j : Fin (n+1) → ℕ) (seed : Finset (Fin (n+1)))
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (weight : Fin (n+1) → ℝ) :
    let q := ν.real {1}
    let P := Measure.pi fun i => clockRowLaw (j i) ν
    let f := fun i => if i∈seed then ⊥ else rowHitFiltration (j i)
    let F := simultaneousRowFiltration f
    let S := Finset.univ \ seed
    let A := fun i (t : NNReal) (w : ∀ i,(Fin (j i) → ℝ) × ℕ) => firstRowExposure (j i) q t (w i)
    let X := fun i (t : NNReal) w => weight i*(rowHitCount (j i) t (w i)-A i t w)
    let B := fun t w => ∑ i∈S,(weight i)^2*A i t w
    Martingale (fun t w => (∑ i∈S,X i t w)^2-B t w) F P ∧
      Measurable[physicalPredictableSpace F] (fun p : NNReal × (∀ i,(Fin (j i) → ℝ) × ℕ) => B p.1 p.2) ∧
      (∀ w,B 0 w=0 ∧ Continuous (fun t => B t w) ∧ Monotone (fun t => B t w)) ∧
      ∀ w s t,s≤t → B t w-B s w≤(∑ i∈S,(weight i)^2*(q*j i))*((t:ℝ)-(s:ℝ)) := by
  intro q P f F S A X B
  let μ := fun i => clockRowLaw (j i) ν
  let x := fun i (t : NNReal) (z : (Fin (j i) → ℝ) × ℕ) => rowHitCount (j i) t z-firstRowExposure (j i) q t z
  have atRow i (hi : i∈S) : f i=rowHitFiltration (j i) := if_neg (mem_sdiff.mp hi).2
  have raw i (hi : i∈S) : Martingale (x i) (f i) (μ i) := by rw [atRow i hi];exact actual_row_hit_martingale _ ν
  have diag i (hi : i∈S) : Martingale (fun t w => (X i t w)^2-weight i^2*A i t w) F P := by
    have m := (original_row_first_hit_predictable_bracket (j i) ν).2.1
    rw [←atRow i hi] at m
    have up := lift_independent_row_martingale μ f i _ m
    convert up.smul (weight i^2) using 1
    funext t w;dsimp [X,A];ring
  have bound i (t : NNReal) (z) : |x i t z|≤1+(q*j i)*t := by
    have lim := first_row_exposure_increments (j i) (show 0≤q from measureReal_nonneg) (show q≤1 from measureReal_le_one) z 0 t (zero_le _)
    simp only [NNReal.coe_zero,sub_zero,show firstRowExposure (j i) q 0 z=0 by simp [firstRowExposure]] at lim
    dsimp only [x,rowHitCount]
    by_cases h : z∈rowHit (j i) t <;> simp only [Set.indicator_apply,h,if_true,if_false] <;>
      apply abs_le.mpr <;> constructor <;> linarith only [lim.1,lim.2]
  have cross i (hi : i∈S) k (hk : k∈S) (ne : i≠k) : Martingale (fun t w => X i t w*X k t w) F P := by
    have integ t u : Integrable (fun w => x i t (w i)*x k u (w k)) P := by
      have mi := (lift_independent_row_martingale μ f i _ (raw i hi)).integrable t
      have mk := (lift_independent_row_martingale μ f k _ (raw k hk)).integrable u
      apply (integrable_const ((1+(q*j i)*t)*(1+(q*j k)*u))).mono' (mi.aestronglyMeasurable.mul mk.aestronglyMeasurable)
      exact .of_forall fun w => (abs_mul _ _).le.trans (mul_le_mul (bound i t (w i)) (bound k u (w k))
        (abs_nonneg _) ((abs_nonneg _).trans (bound i t (w i))))
    have rawCross := cross_row_martingale μ f ne _ _ (raw i hi) (raw k hk) integ
    convert rawCross.smul (weight i*weight k) using 1
    funext t w;dsimp [X,x,A];ring
  have pth i z := (original_row_first_hit_predictable_bracket (j i) ν).2.2.2 z
  have paths (w) : B 0 w=0 ∧ Continuous (fun t => B t w) ∧ Monotone (fun t => B t w) := by
    refine ⟨sum_eq_zero (fun i _ => by simp [A,firstRowExposure]),?_,?_⟩
    · exact continuous_finset_sum S fun i _ => continuous_const.mul (pth i (w i)).2.1
    · intro s t st
      exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ((pth i (w i)).2.2 st) (sq_nonneg _))
  have ad : Adapted F B := by
    intro t
    apply Finset.stronglyMeasurable_sum
    intro i hi
    have obs : StronglyMeasurable[f i t] (firstRowExposure (j i) q t) := by rw [atRow i hi];exact first_exposure_observed ..
    exact stronglyMeasurable_const.mul (obs.comp_measurable (@measurable_pi_apply _ _ (fun i => f i t) i))
  refine ⟨square_of_orthogonal_sum P F X (fun i t w => weight i^2*A i t w) S diag cross,?_,paths,?_⟩
  · have eq (p : NNReal × (∀ i,(Fin (j i) → ℝ) × ℕ)) : B p.1 p.2=(pastSup B p).toReal :=
      (past_sup_recovers_continuous B p.2 (paths p.2).1 (paths p.2).2.1 (paths p.2).2.2 p.1).symm
    rw [funext eq]
    exact ENNReal.measurable_toReal.comp (past_sup_predictable F ad)
  · intro w s t st
    dsimp only [B]
    rw [←Finset.sum_sub_distrib,Finset.sum_mul]
    apply sum_le_sum
    intro i _
    rw [←mul_sub,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((first_row_exposure_increments (j i) (show 0≤q from measureReal_nonneg)
      (show q≤1 from measureReal_le_one) (w i) s t st).2) (sq_nonneg _)
end GTAll.Clocks
