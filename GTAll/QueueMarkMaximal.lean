import GTAll.DeadlineTwoMean
import GTAll.WeightedEntryTimes

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Revealment GTAll.Path
open Classical

/-- Uniform mean-square bound for the entire threshold-two count up to a
deterministic cutoff. There is no union over ranks or logarithmic loss.
The centering includes exactly the eligible nonseed threshold-two rows. -/
theorem early_two_mark_maximal {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (L seed : Finset V) (q : V → ℕ) (two : ∀ v∈L \ seed,q v=2) (R : ℕ) (room : R≤n)
    {p : ℝ} (hp : 0<p) (h1 : p<1) :
    let P := Measure.pi (fun _ : V => cube (fun _ : Fin n => p) (fun _ => ⟨hp,h1⟩))
    let N := ((L \ seed).card:ℝ)
    let B (x : V → Bits (Fin n)) r := ((bornOutside L seed q n x r).card:ℝ)
    (∫ x,(running (fun r => B x r-N*twoBirth p r) R)^2 ∂P)≤16*(N*(R.choose 2:ℝ)*p^2) := by
  let T := L \ seed
  let ν := cube (fun _ : Fin n => p) (fun _ => ⟨hp,h1⟩)
  let P := Measure.pi (fun _ : V => ν)
  let X (v : V) (x : V → Bits (Fin n)) (r : ℕ) := deadlineRow T q r v (x v)
  let B (x : V → Bits (Fin n)) r := ((bornOutside L seed q n x r).card:ℝ)
  have total (x) (r : ℕ) : B x r=∑ v,X v x r := by
    dsimp [B,X,bornOutside,deadlineRow,T]
    rw [sum_boole]
    apply congrArg (fun t : Finset V => (t.card:ℝ))
    ext v
    simp
  have mp (v : V) := GTAll.Clocks.coordinate_law (fun _ : V => ν) v
  have coords : iIndepFun (fun v => Function.eval v) P := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun v => (mp v).aemeasurable)).mpr
    simp only [fun v => (mp v).map_eq]
    exact Measure.map_id
  have ind : iIndepFun X P := coords.comp (fun v a r => deadlineRow T q r v a) (fun _ => measurable_of_countable _)
  have lp v r : MemLp (fun x => X v x r) 2 P :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr Integrable.of_finite
  have zero (v x) : X v x 0=0 := by
    by_cases mem : v∈T
    · simp [X,deadlineRow,two v mem]
    · simp [X,deadlineRow,mem]
  have mono (v x r) (_ : r<R) : X v x r≤X v x (r+1) := by
    dsimp only [X,deadlineRow]
    split_ifs with a b b
    · rfl
    · exfalso
      apply b
      refine ⟨a.1,a.2.trans (card_le_card ?_)⟩
      intro i hi
      obtain ⟨past,bit⟩ := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,by omega,bit⟩
    · norm_num
    · rfl
  have bound := independent_grid X R (fun _ => measurable_of_countable _) ind lp zero mono
  have endpoint : (∑ v,∫ x,(X v x R)^2 ∂P)=∫ x,B x R ∂P := by
    simp only [total,integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
    apply sum_congr rfl
    intro v _
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by dsimp only [X,deadlineRow]; split <;> norm_num)
  have centered x r (hr : r≤R) : B x r-(T.card:ℝ)*twoBirth p r=
      ∑ v,(X v x r-∫ y,X v y r ∂P) := by
    have mu := deadline_two_mean L seed q two r (hr.trans room) hp h1
    change (∫ y,B y r ∂P)=_ at mu
    rw [←mu,total,sum_sub_distrib]
    simp only [total,integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  have path x (r : ℕ) (hr : r≤R) : running (fun j => B x j-(T.card:ℝ)*twoBirth p j) r=
      running (fun j => ∑ v,(X v x j-∫ y,X v y j ∂P)) r := by
    induction r with
    | zero => simp only [running,centered x 0 (Nat.zero_le _)]
    | succ r ih => simp only [running,ih (by omega),centered x (r+1) hr]
  change (∫ x,(running (fun j => B x j-(T.card:ℝ)*twoBirth p j) R)^2 ∂P)≤_
  simp_rw [fun x => path x R le_rfl]
  rw [endpoint] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left
    ((deadline_mark_rows L seed q 2 R (fun v mem => (two v mem).ge) room hp h1 one_pos).1 R le_rfl).1
    (by norm_num))

end GTAll.Quenched
