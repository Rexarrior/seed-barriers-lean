import Mathlib.Analysis.Calculus.Deriv.MeanValue
import GTAll.PrescribedRows
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace GTAll.Prescribed
open GTAll.Rows Set
variable {ι : Type*} [Fintype ι]

noncomputable def mean (f : ι → ℝ) : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i
noncomputable def weight (degree : ι → ℕ) (d : ℝ) (i : ι) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ((degree i : ℝ)/d)
noncomputable def response (degree : ι → ℕ) (d : ℝ) (g : ℕ → ℝ) (z : ℝ) :=
  ∑ i, weight degree d i * bin z (degree i-1) g
noncomputable def moment (degree : ι → ℕ) (d : ℝ) (j : ℕ) :=
  ∑ i, weight degree d i * ((degree i-1).descFactorial j : ℝ)

theorem weight_sum {degree : ι → ℕ} {d : ℝ} (hd : 0 < d) (hm : mean (fun i => (degree i : ℝ))=d) :
    ∑ i, weight degree d i=1 := by
  unfold weight
  simp only [div_eq_mul_inv,← Finset.mul_sum,← Finset.sum_mul]
  unfold mean at hm
  rw [← mul_assoc,hm,mul_inv_cancel₀ hd.ne']

theorem mix_bound {w v : ι → ℝ} {a b : ℝ} (hw : ∀ i,0 ≤ w i) (hs : ∑ i,w i=1)
    (h : ∀ i, v i ∈ Icc a b) : (∑ i,w i*v i) ∈ Icc a b := by
  constructor
  · calc a = ∑ i,w i*a := by rw [← Finset.sum_mul,hs,one_mul]
         _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).1 (hw i)
  · calc _ ≤ ∑ i,w i*b := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).2 (hw i)
         _ = b := by rw [← Finset.sum_mul,hs,one_mul]

theorem response_smooth (degree : ι → ℕ) (d : ℝ) (g : ℕ → ℝ) (j : WithTop ℕ∞) :
    ContDiff ℝ j (response degree d g) := by
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul (bin_smooth _ _ _)

theorem iterated_response (degree : ι → ℕ) (d : ℝ) (g : ℕ → ℝ) (j : ℕ) (z : ℝ) :
    iteratedDeriv j (response degree d g) z =
      ∑ i, weight degree d i*((degree i-1).descFactorial j : ℝ)*bin z (degree i-1-j) (delta^[j] g) := by
  classical
  let row (i : ι) (z : ℝ) := weight degree d i*bin z (degree i-1) g
  have sm (i : ι) := (contDiff_const.mul (bin_smooth (degree i-1) g j) :
      ContDiff ℝ j (row i))
  have e (t : Finset ι) : iteratedDeriv j (fun z => ∑ i ∈ t,row i z) z =
      ∑ i ∈ t,iteratedDeriv j (row i) z := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have hz (n : ℕ) : iteratedDeriv n (fun _ : ℝ => (0:ℝ)) = fun _ => 0 := by
        induction n with
        | zero => simp
        | succ n ih => funext x; rw [iteratedDeriv_succ,ih,deriv_const]
      exact congrFun (hz j) z
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      change iteratedDeriv j (row i + fun z => ∑ a ∈ t,row a z) z = _
      have st : ContDiff ℝ j (fun z => ∑ a ∈ t,row a z) := ContDiff.sum (fun a _ => sm a)
      rw [iteratedDeriv_add (sm i).contDiffAt st.contDiffAt,ih]
  change iteratedDeriv j (fun z => ∑ i,row i z) z = _
  rw [e]
  apply Finset.sum_congr rfl
  intro i _
  change iteratedDeriv j (fun z => weight degree d i*bin z (degree i-1) g) z = _
  rw [iteratedDeriv_const_mul (bin_smooth (degree i-1) g j).contDiffAt,iteratedDeriv_eq_iterate,bin_deriv_iter]
  ring

theorem response_at_zero (degree : ι → ℕ) (d : ℝ) (g : ℕ → ℝ) (j : ℕ) :
    iteratedDeriv j (response degree d g) 0 = moment degree d j*(delta^[j] g) 0 := by
  rw [iterated_response]; simp only [at_zero]
  exact (Finset.sum_mul _ _ _).symm

theorem probability_properties [Nonempty ι] {degree : ι → ℕ} {d : ℝ} {g : ℕ → ℝ}
    (hd : 0 < d) (hm : mean (fun i => (degree i : ℝ))=d) (pos : ∀ i,0 < degree i)
    (g0 : g 0=0) (cdf : ∀ j, g j ∈ Icc 0 1) (mono : Monotone g) :
    response degree d g 0=0 ∧ MonotoneOn (response degree d g) (Icc 0 1) ∧
    (∀ z ∈ Ico 0 1, response degree d g z<1) := by
  have w0 (i : ι) : 0 < weight degree d i := by
    unfold weight; exact mul_pos (inv_pos.mpr (by exact_mod_cast Fintype.card_pos)) (div_pos (by exact_mod_cast pos i) hd)
  have ws := weight_sum hd hm
  refine ⟨by simp [response,at_zero,g0],?_,?_⟩
  · apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (response_smooth degree d g 1).continuous.continuousOn
      ((response_smooth degree d g 1).differentiable le_rfl).differentiableOn
    intro z hz
    rw [interior_Icc] at hz
    rw [← iteratedDeriv_one,iterated_response]
    apply Finset.sum_nonneg
    intro i _
    have low := bin_mono_payoff hz.1.le hz.2.le (degree i-1-1)
      (g := fun _ => 0) (h := delta g) (fun j => sub_nonneg.mpr (mono (Nat.le_succ j)))
    rw [bin_constant] at low
    exact mul_nonneg (mul_nonneg (w0 i).le (Nat.cast_nonneg _)) low
  · intro z hz; unfold response
    calc _ < ∑ i,weight degree d i*1 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            (fun i _ => mul_lt_mul_of_pos_left (no_marks z hz.1 hz.2 _ g g0 (fun j => (cdf j).2)) (w0 i))
         _ = 1 := by simpa using ws

end GTAll.Prescribed
