import GTAll.PathProbability

-- Extension of GTAll.Path.independent_grid from the frozen v58 base.
-- Deterministic row signs are removed by exchange of ghost copies.

namespace GTAll.Path

open MeasureTheory ProbabilityTheory Finset
open scoped Classical
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Exact constant on a finite deterministic grid, for arbitrary independent row laws
    on a common probability space. -/
theorem signed_independent_grid (sg : Signs ι) (X : ι → Ω → ℕ → ℝ) (n : ℕ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hl : ∀ i k,MemLp (fun x => X i x k) 2 μ)
    (hz : ∀ i x,X i x 0=0) (hmono : ∀ i x k,k<n → X i x k ≤ X i x (k+1)) :
    (∫ x,(running (fun k => ∑ i,sign (sg i)*(X i x k-∫ y,X i y k ∂μ)) n)^2 ∂μ) ≤
      16*∑ i,∫ x,(X i x n)^2 ∂μ := by
  let Y (x : Ω) (k : ℕ) := ∑ i,X i x k
  let D (a : Ω × Ω) (k : ℕ) := Y a.1 k-Y a.2 k
  let A (b : Signs ι) (a : Ω × Ω) (k : ℕ) := ∑ i, sign (b i)*(X i a.1 k-X i a.2 k)
  let e (x : Ω) := ∑ i,(X i x n)^2
  let H (v : ι → (ℕ → ℝ) × (ℕ → ℝ)) :=
    (running (fun k => ∑ i,((v i).1 k-(v i).2 k)) n)^2
  have mh : Measurable H := (measurable_running _ (fun k => Finset.measurable_sum _ (fun i _ =>
    ((measurable_pi_apply k).comp (measurable_fst.comp (measurable_pi_apply i))).sub
    ((measurable_pi_apply k).comp (measurable_snd.comp (measurable_pi_apply i))))) n).pow_const 2
  have first : MeasurePreserving (Prod.fst : Ω × Ω → Ω) (μ.prod μ) μ := ⟨measurable_fst,by simp⟩
  have second : MeasurePreserving (Prod.snd : Ω × Ω → Ω) (μ.prod μ) μ := ⟨measurable_snd,by simp⟩
  have lpY (k : ℕ) : MemLp (fun x => Y x k) 2 μ := memLp_finset_sum univ (fun i _ => hl i k)
  have lpA (b : Signs ι) (k : ℕ) : MemLp (fun a => A b a k) 2 (μ.prod μ) :=
    memLp_finset_sum univ (fun i _ => (((hl i k).comp_measurePreserving first).sub
      ((hl i k).comp_measurePreserving second)).const_mul _)
  have intA (b : Signs ι) : Integrable (fun a => (running (A b a) n)^2) (μ.prod μ) :=
    (lp_running _ (lpA b) n).integrable_sq
  have symm (b : Signs ι) : (∫ a,(running (A b a) n)^2 ∂μ.prod μ) =
      ∫ a,(running (D a) n)^2 ∂μ.prod μ := by
    have eq1 (a : Ω × Ω) : H (fun i => exchange (b i) (X i a.1,X i a.2))=(running (A b a) n)^2 := by
      dsimp only [H,A]
      congr 2
      funext k; apply sum_congr rfl; intro i _
      cases hb : b i <;> simp [exchange,sign]
    have eq2 (a : Ω × Ω) : H (fun i => (X i a.1,X i a.2))=(running (D a) n)^2 := by
      simp [H,D,Y,sum_sub_distrib]
    simpa only [eq1,eq2] using copy_exchange X hm hi b H mh
  let W (x : Ω) (k : ℕ) := ∑ i,sign (sg i)*X i x k
  have wp (k : ℕ) : MemLp (fun x => W x k) 2 μ := memLp_finset_sum univ (fun i _ => (hl i k).const_mul _)
  have cen (x : Ω) (k : ℕ) : (∑ i,sign (sg i)*(X i x k-∫ y,X i y k ∂μ)) = W x k-∫ y,W y k ∂μ := by
    simp [W, mul_sub, sum_sub_distrib, integral_finset_sum _ (fun i _ =>
      ((hl i k).const_mul (sign (sg i))).integrable one_le_two), integral_const_mul]
  simp only [cen]
  apply (ghost_jensen W wp n).trans
  have eqD (a : Ω × Ω) : (fun k => W a.1 k-W a.2 k)=A sg a := by
    funext k
    simp [W,A,mul_sub,sum_sub_distrib]
  simp_rw [eqD]
  rw [symm sg]
  let c := (Fintype.card (Signs ι) : ℝ)⁻¹
  have signs_int : Integrable (fun a => average (fun b => (running (A b a) n)^2)) (μ.prod μ) :=
    (integrable_finset_sum univ (fun b _ => intA b)).const_mul c
  have integral_avg :
      (∫ a,average (fun b => (running (A b a) n)^2) ∂μ.prod μ)=∫ a,(running (D a) n)^2 ∂μ.prod μ := by
    simp [average,integral_const_mul,integral_finset_sum _ (fun b _ => intA b),symm,
      nsmul_eq_mul,Fintype.card_ne_zero]
  rw [← integral_avg]
  have me : Measurable e := Finset.measurable_sum _ (fun i _ =>
    ((measurable_pi_apply n).comp (hm i)).pow_const 2)
  have left : Integrable (fun a : Ω × Ω => e a.1) (μ.prod μ) := integrable_finset_sum _
    (fun i _ => ((hl i n).comp_measurePreserving first).integrable_sq)
  have right : Integrable (fun a : Ω × Ω => e a.2) (μ.prod μ) := integrable_finset_sum _
    (fun i _ => ((hl i n).comp_measurePreserving second).integrable_sq)
  apply (integral_mono signs_int ((left.add right).const_mul 8) (fun a =>
    signed_pair (fun i => X i a.1) (fun i => X i a.2) n (fun i => hz i _) (fun i => hz i _)
      (fun i => hmono i _) (fun i => hmono i _))).trans_eq
  change (∫ a : Ω × Ω,8*(e a.1+e a.2) ∂μ.prod μ) = _
  rw [integral_const_mul,integral_add left right,integral_push first e me,integral_push second e me]
  dsimp only [e]
  rw [integral_finset_sum _ (fun i _ => (hl i n).integrable_sq)]
  ring

/-- Independent arbitrary real arrival times and signed real weights, sampled
on any increasing finite grid of cut heights starting at u. No upper
support, tie-breaking, positivity of weights or distributional continuity. -/
theorem signed_arrivals {u : ℝ} (h : ℕ → ℝ) (start : h 0=u) (inc : Monotone h)
    (T : ι → Ω → ℝ) (tm : ∀ i,Measurable (T i)) (ind : iIndepFun T μ)
    (z : ι → ℝ) (v : ℕ) :
    let G (k : ℕ) (x : Ω) := ∑ i,if u<T i x ∧ T i x≤h k then z i else 0
    (∫ x,(running (fun k => G k x-∫ y,G k y ∂μ) v)^2 ∂μ) ≤
      16*∑ i,(z i)^2*μ.real {x | u<T i x ∧ T i x≤h v} := by
  let event (i : ι) (k : ℕ) := {x | u<T i x ∧ T i x≤h k}
  let lift (i : ι) (r : ℝ) (k : ℕ) := if u<r ∧ r≤h k then |z i| else 0
  let X (i : ι) (x : Ω) (k : ℕ) := lift i (T i x) k
  let sg (i : ι) := decide (0 ≤ z i)
  have hsg (i : ι) : sign (sg i)*|z i|=z i := by
    by_cases hi : 0 ≤ z i
    · simp [sg,sign,hi,abs_of_nonneg hi]
    · simp [sg,sign,hi,abs_of_neg (lt_of_not_ge hi)]
  have ev (i k) : MeasurableSet (event i k) :=
    (measurableSet_lt measurable_const (tm i)).inter (measurableSet_le (tm i) measurable_const)
  have lm (i : ι) : Measurable (lift i) := measurable_pi_lambda _ (fun k =>
    Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)) measurable_const measurable_const)
  have hl (i k) : MemLp (fun x => X i x k) 2 μ := by
    have eq : (fun x => X i x k)=(event i k).indicator (fun _ => |z i|) := by
      funext x; simp [X,lift,event,Set.indicator_apply]
    rw [eq]; exact (memLp_const _).indicator (ev i k)
  have hz i x : X i x 0=0 := by simp [X,lift,start]
  have mono i x k (_ : k<v) : X i x k≤X i x (k+1) := by
    have d := inc (Nat.le_succ k)
    unfold X lift
    split_ifs with old newHit newHit
    · exact le_rfl
    · exact (newHit ⟨old.1,old.2.trans d⟩).elim
    · exact abs_nonneg _
    · exact le_rfl
  have idw i x k : (if u<T i x ∧ T i x≤h k then z i else 0)=sign (sg i)*X i x k := by
    unfold X lift; split_ifs <;> simp [hsg]
  have endpoint (i : ι) : (∫ x,(X i x v)^2 ∂μ)=(z i)^2*μ.real (event i v) := by
    have eq : (fun x => (X i x v)^2)=(event i v).indicator (fun _ => (z i)^2) := by
      funext x; by_cases hit : x∈event i v <;> simp [X,lift,event,Set.indicator_apply] at hit ⊢
    rw [eq,integral_indicator (ev i v),setIntegral_const]; simp [mul_comm]
  have b := signed_independent_grid sg X v (fun i => (lm i).comp (tm i))
    (ind.comp _ lm) hl hz mono
  simp_rw [endpoint] at b
  dsimp only
  simp_rw [idw,integral_finset_sum _ (fun i _ => ((hl i _).const_mul (sign (sg i))).integrable one_le_two),
    integral_const_mul,←sum_sub_distrib,←mul_sub]
  exact b

end GTAll.Path

