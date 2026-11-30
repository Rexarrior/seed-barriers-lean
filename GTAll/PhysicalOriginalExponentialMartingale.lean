import GTAll.PhysicalExponentialStage
import GTAll.PhysicalOriginalNaturalQuadratic
namespace GTAll.Clocks
open MeasureTheory Finset Real GTAll.Pairing GTAll.ClockQueue

theorem physical_exponential_telescope {n : ℕ} (h : ℕ) (w : Fin n → ℝ) (t : NNReal) (j F : ℝ → ℝ) :
    exp (∑ i ∈ univ.filter (fun i : Fin n => i.val<h),weightedAtRank j F i t w)=
      1+∑ i ∈ univ.filter (fun i : Fin n => i.val<h),relativeExponential j F i t w := by
  induction h with
  | zero => simp
  | succ h ih =>
    by_cases ok : h<n
    · let i : Fin n := ⟨h,ok⟩
      have eq : univ.filter (fun b : Fin n => b.val<h+1)=insert i (univ.filter (fun b : Fin n => b.val<h)) := by
        ext a;simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
        change a.val<h+1 ↔ a.val=h ∨ a.val<h
        omega
      have prev : Iio i=univ.filter (fun b : Fin n => b.val<h) := by ext a;simp [i,Fin.lt_def]
      have outside : i∉univ.filter (fun b : Fin n => b.val<h) := by simp [i]
      rw [eq,sum_insert outside,sum_insert outside,exp_add,relativeExponential,prev]
      linarith only [ih,show exp (weightedAtRank j F i t w)*exp (∑ b ∈ univ.filter (fun b : Fin n => b.val<h),weightedAtRank j F b t w)=exp (∑ b ∈ univ.filter (fun b : Fin n => b.val<h),weightedAtRank j F b t w)*(exp (weightedAtRank j F i t w)-1)+exp (∑ b ∈ univ.filter (fun b : Fin n => b.val<h),weightedAtRank j F b t w) by ring]
    · have eq : univ.filter (fun i : Fin n => i.val<h+1)=univ.filter (fun i : Fin n => i.val<h) := by
        ext i;simp [show i.val<h by omega,show i.val<h+1 by omega]
      rw [eq];exact ih

theorem physical_rank_exponential_martingale (k h : ℕ) {j F : ℝ → ℝ}
    (cj : Continuous j) (df : ∀ x,HasDerivAt F (exp (j x)-1) x) :
    Martingale (fun t w => exp (∑ i ∈ univ.filter (fun i : Fin (k+1) => i.val<h),weightedAtRank j F i t w))
      (rankCalendarFiltration (k+1) h) (waitingVectorLaw (k+1)) := by
  simp_rw [physical_exponential_telescope]
  exact (martingale_const _ _ (1:ℝ)).add (sum_finite_martingales _ _ _ _
    (fun i hi => exponential_increment_is_martingale i (mem_filter.mp hi).2 cj df))

theorem physical_exponential_in_original_filtration {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) [Nonempty (Fin (endCount (k+1)))] (owner : Fin (endCount (k+1)) → V) (R : V → ℕ) (seed : Finset V)
    (j : ℝ → ℝ) (cj : Continuous j) :
    let n := k+1
    let P := clockProduct (endCount n)
    let f := markedRingFiltration owner R seed n
    ∃ Z : NNReal → (Fin (endCount n) → ℝ) → ℝ,Martingale Z f P ∧ (∀ t w,0<Z t w) ∧
      ∀ᵐ w ∂P,∀ t,Z t w=exp (actualJumpPay owner R seed n j t w-
        actualExposure owner R seed n (fun x => exp (j x)-1) t w) := by
  intro n P f
  let g := fun x => exp (j x)-1
  let F := fun u => ∫ x in (0:ℝ)..u,g x
  have cg : Continuous g := (continuous_exp.comp cj).sub continuous_const
  have df (x) : HasDerivAt F (g x) x := intervalIntegral.integral_hasDerivAt_right
    (cg.intervalIntegrable _ _) cg.aestronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
  let JF := fun u => ∫ x in (0:ℝ)..u,j x
  have dj (x) : HasDerivAt JF (j x) x := intervalIntegral.integral_hasDerivAt_right
    (cj.intervalIntegrable _ _) cj.aestronglyMeasurable.stronglyMeasurableAtFilter cj.continuousAt
  let valid := reserve_valid owner R seed
  let pairs := rankPairs (reserveEnd owner R seed) (addMark owner R seed) valid n ∅ (Function.Embedding.refl _)
  let H := fun r => stoppedPairCount owner R seed ∅ (pairs r)
  let S := fun r => univ.filter (fun i : Fin n => i.val<H r)
  let Q := (rankLaw n).prod (waitingVectorLaw n)
  let L := rankSectionFiltration (fun r => rankCalendarFiltration n (H r))
  let X := fun (t : NNReal) (p : RankTape n × (Fin n → ℝ)) => exp (∑ i ∈ S p.1,weightedAtRank j F i t p.2)
  obtain ⟨U,law,records,past⟩ := original_marked_past_on_joint_calendar n owner R seed
  obtain ⟨J,adJ,jump⟩ := simultaneous_weighted_jump owner R seed n j cj
  obtain ⟨A,adA,exposure⟩ := simultaneous_weighted_exposure owner R seed n (endCount_eq n) cg df
  let Z := fun (t : NNReal) w => exp (J t w-A t w)
  have ad : Adapted f Z := fun t => (Real.measurable_exp.comp ((adJ t).sub (adA t)).measurable).stronglyMeasurable
  have mx : Martingale X L Q := finite_rank_mixture_martingale _ _ (fun r => rankCalendarFiltration n (H r)) _
    (fun r => physical_rank_exponential_martingale k (H r) cj df)
  refine ⟨Z,martingale_descent_through_original_observations P Q U law f L Z X ad mx ?_ past,
    fun t w => exp_pos _,?_⟩
  · intro t
    filter_upwards [records,jump,exposure,original_stopped_weighted_exposure owner R seed n (endCount_eq n)]
      with w rec jr ar int
    let p := activePrefix owner R seed n ∅ (priorityList (Tuple.sort w))
    have one := rank_jump_and_cost_agree w p (U w).2 (H (U w).1) _ rec t cj dj
    have two := rank_jump_and_cost_agree w p (U w).2 (H (U w).1) _ rec t cg df
    change exp (J t w-A t w)=exp (∑ i ∈ S (U w).1,weightedAtRank j F i t (U w).2)
    rw [(jr t).trans one.1,(ar t).trans ((int g cg t t.coe_nonneg).trans two.2),calendar_weighted_total,sub_neg_eq_add]
  · filter_upwards [jump,exposure] with w jr ar
    intro t
    exact congrArg exp (congrArg₂ (·-·) (jr t) (ar t))
end GTAll.Clocks
