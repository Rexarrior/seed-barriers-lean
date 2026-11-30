import GTAll.PrescribedFourthGhost
import GTAll.PrescribedFourthGatePair
import GTAll.PathProbability
namespace GTAll.Path
open MeasureTheory ProbabilityTheory Finset
open scoped Classical
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Fourth moment maximal estimate on any finite grid for independent
rows with one jump on the observed cell. The weight and gate may depend
on the entire row, and the right side only involves its endpoint. -/
theorem independent_single_jump_fourth (X : ι → Ω → ℕ → ℝ) (n : ℕ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hl : ∀ i k,MemLp (fun x => X i x k) 4 μ)
    (g : ι → Ω → ℕ) (single : ∀ i x k,k≤n → X i x k=if g i x<k then X i x n else 0) :
    (∫ x,(running (fun k => ∑ i,(X i x k-∫ y,X i y k ∂μ)) n)^4 ∂μ) ≤
      192*∫ x,(∑ i,(X i x n)^2)^2 ∂μ := by
  let Y (x : Ω) (k : ℕ) := ∑ i,X i x k
  let D (a : Ω × Ω) (k : ℕ) := Y a.1 k-Y a.2 k
  let A (b : Signs ι) (a : Ω × Ω) (k : ℕ) := ∑ i, sign (b i)*(X i a.1 k-X i a.2 k)
  let e (x : Ω) := (∑ i,(X i x n)^2)^2
  let H (v : ι → (ℕ → ℝ) × (ℕ → ℝ)) :=
    (running (fun k => ∑ i,((v i).1 k-(v i).2 k)) n)^4
  have mh : Measurable H := (measurable_running _ (fun k => Finset.measurable_sum _ (fun i _ =>
    ((measurable_pi_apply k).comp (measurable_fst.comp (measurable_pi_apply i))).sub
    ((measurable_pi_apply k).comp (measurable_snd.comp (measurable_pi_apply i))))) n).pow_const 4
  have first : MeasurePreserving (Prod.fst : Ω × Ω → Ω) (μ.prod μ) μ := ⟨measurable_fst,by simp⟩
  have second : MeasurePreserving (Prod.snd : Ω × Ω → Ω) (μ.prod μ) μ := ⟨measurable_snd,by simp⟩
  have lpY (k : ℕ) : MemLp (fun x => Y x k) 4 μ := memLp_finset_sum univ (fun i _ => hl i k)
  have lpA (b : Signs ι) (k : ℕ) : MemLp (fun a => A b a k) 4 (μ.prod μ) :=
    memLp_finset_sum univ (fun i _ => (((hl i k).comp_measurePreserving first).sub
      ((hl i k).comp_measurePreserving second)).const_mul _)
  have intA (b : Signs ι) : Integrable (fun a => (running (A b a) n)^4) (μ.prod μ) :=
    (lp_running_four _ (lpA b) n) |> integral_fourth
  have symm (b : Signs ι) : (∫ a,(running (A b a) n)^4 ∂μ.prod μ) =
      ∫ a,(running (D a) n)^4 ∂μ.prod μ := by
    have eq1 (a : Ω × Ω) : H (fun i => exchange (b i) (X i a.1,X i a.2))=(running (A b a) n)^4 := by
      dsimp only [H,A]
      congr 2
      funext k; apply sum_congr rfl; intro i _
      cases hb : b i <;> simp [exchange,sign]
    have eq2 (a : Ω × Ω) : H (fun i => (X i a.1,X i a.2))=(running (D a) n)^4 := by
      simp [H,D,Y,sum_sub_distrib]
    simpa only [eq1,eq2] using copy_exchange X hm hi b H mh
  have center (x : Ω) (k : ℕ) : ∑ i,(X i x k-∫ y,X i y k ∂μ)=Y x k-∫ y,Y y k ∂μ := by
    simp [Y,sum_sub_distrib,integral_finset_sum _ (fun i _ => (hl i k).integrable (by norm_num))]
  simp only [center]
  apply (ghost_jensen_fourth Y lpY n).trans
  change (∫ a,(running (D a) n)^4 ∂μ.prod μ) ≤ _
  let c := (Fintype.card (Signs ι) : ℝ)⁻¹
  have signs_int : Integrable (fun a => average (fun b => (running (A b a) n)^4)) (μ.prod μ) :=
    (integrable_finset_sum univ (fun b _ => intA b)).const_mul c
  have integral_avg :
      (∫ a,average (fun b => (running (A b a) n)^4) ∂μ.prod μ)=∫ a,(running (D a) n)^4 ∂μ.prod μ := by
    simp [average,integral_const_mul,integral_finset_sum _ (fun b _ => intA b),symm,
      nsmul_eq_mul,Fintype.card_ne_zero]
  rw [← integral_avg]

  have squares (i) : MemLp (fun x => (X i x n)^2) 2 μ := by
    apply (memLp_two_iff_integrable_sq ((hl i n).1.pow 2)).mpr
    change Integrable (fun x => ((X i x n)^2)^2) μ
    simpa only [←pow_mul] using integral_fourth (hl i n)
  have energy : Integrable e μ := (memLp_finset_sum univ (fun i _ => squares i)).integrable_sq
  have me : Measurable e := (Finset.measurable_sum _ (fun i _ =>
    ((measurable_pi_apply n).comp (hm i)).pow_const 2)).pow_const 2
  have left : Integrable (fun a : Ω × Ω => e a.1) (μ.prod μ) := (first.integrable_comp me.aestronglyMeasurable).mpr energy
  have right : Integrable (fun a : Ω × Ω => e a.2) (μ.prod μ) := (second.integrable_comp me.aestronglyMeasurable).mpr energy
  have comparison (a : Ω × Ω) (s : Signs ι) :
      running (A s a) n=running (fun k => signedBefore (fun i => g i a.1) (fun i => X i a.1 n) s k-
        signedBefore (fun i => g i a.2) (fun i => X i a.2 n) s k) n := by
    have point (k) (hk : k≤n) : A s a k=signedBefore (fun i => g i a.1) (fun i => X i a.1 n) s k-
        signedBefore (fun i => g i a.2) (fun i => X i a.2 n) s k := by
      unfold A signedBefore
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [single i a.1 k hk,single i a.2 k hk]
      split_ifs <;> ring
    suffices ∀ m,m≤n → running (A s a) m=running (fun k => signedBefore (fun i => g i a.1) (fun i => X i a.1 n) s k-
        signedBefore (fun i => g i a.2) (fun i => X i a.2 n) s k) m by exact this n le_rfl
    intro m
    induction m with
    | zero => intro h; exact congrArg abs (point 0 h)
    | succ m ih => intro h; simp only [running,point (m+1) h,ih (Nat.le_of_succ_le h)]
  have paid (a : Ω × Ω) : average (fun s => (running (A s a) n)^4)≤96*(e a.1+e a.2) := by
    simp_rw [comparison]
    exact gate_pair_fourth_maximal _ _ _ _ n
  apply (integral_mono signs_int ((left.add right).const_mul 96) paid).trans_eq
  change (∫ a : Ω × Ω,96*(e a.1+e a.2) ∂μ.prod μ)=192*∫ x,e x ∂μ
  rw [integral_const_mul,integral_add left right,integral_push first e me,integral_push second e me]
  ring
end GTAll.Path
