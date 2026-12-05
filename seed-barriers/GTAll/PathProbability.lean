import GTAll.PathGhost
import GTAll.PathPair

namespace GTAll.Path

open MeasureTheory ProbabilityTheory Finset
open scoped Classical
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Exact constant on a finite deterministic grid, for arbitrary independent row laws
    on a common probability space. -/
theorem independent_grid (X : ι → Ω → ℕ → ℝ) (n : ℕ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hl : ∀ i k,MemLp (fun x => X i x k) 2 μ)
    (hz : ∀ i x,X i x 0=0) (hmono : ∀ i x k,k<n → X i x k ≤ X i x (k+1)) :
    (∫ x,(running (fun k => ∑ i,(X i x k-∫ y,X i y k ∂μ)) n)^2 ∂μ) ≤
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
  have center (x : Ω) (k : ℕ) : ∑ i,(X i x k-∫ y,X i y k ∂μ)=Y x k-∫ y,Y y k ∂μ := by
    simp [Y,sum_sub_distrib,integral_finset_sum _ (fun i _ => (hl i k).integrable one_le_two)]
  simp only [center]
  apply (ghost_jensen Y lpY n).trans
  change (∫ a,(running (D a) n)^2 ∂μ.prod μ) ≤ _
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

end GTAll.Path
