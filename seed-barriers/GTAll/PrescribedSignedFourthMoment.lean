import GTAll.PathSigns

namespace GTAll.Path
open Finset
open scoped Classical
variable {I : Type*} [Fintype I]

private noncomputable def flipOne (i : I) : Signs I ≃ Signs I where
  toFun z j := if j=i then !(z j) else z j
  invFun z j := if j=i then !(z j) else z j
  left_inv z := by funext j; by_cases h : j=i <;> simp [h]
  right_inv z := by funext j; by_cases h : j=i <;> simp [h]

private theorem sign_avg_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    average (fun z => f z+g z)=average f+average g := by
  simp only [average,sum_add_distrib,mul_add]
private theorem sign_avg_scale {Ω : Type*} [Fintype Ω] (x : ℝ) (f : Ω → ℝ) :
    average (fun z => x*f z)=x*average f := by
  simp only [average,←mul_sum]; ring
private theorem sign_avg_const (x : ℝ) : average (fun _ : Signs I => x)=x := by
  simp [average,nsmul_eq_mul,Fintype.card_ne_zero,mul_assoc]
private theorem sign_avg_reindex (e : Signs I ≃ Signs I) (f : Signs I → ℝ) :
    average (fun ω => f (e ω))=average f := by unfold average; rw [e.sum_comp]

/-- Exact fourth moment over independent fair signs, including the
diagonal correction. This is used for fourth-moment bounds on a
compact mesh cell in the tightness argument. -/
theorem signed_fourth_moment (w : I → ℝ) (s : Finset I) :
    average (fun z : Signs I => (∑ i∈s,sign (z i)*w i)^2)=∑ i∈s,(w i)^2 ∧
    average (fun z : Signs I => (∑ i∈s,sign (z i)*w i)^4)=
      3*(∑ i∈s,(w i)^2)^2-2*(∑ i∈s,(w i)^4) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [average]
  | @insert i s hi ih =>
    let F (z : Signs I) := ∑ j∈s,sign (z j)*w j
    let e := flipOne i
    let G (z : Signs I) := sign (z i)*w i+F z
    have past (z : Signs I) : F (e z)=F z := by
      apply sum_congr rfl
      intro j hj
      have ne : j≠i := by rintro rfl; exact hi hj
      simp [e,flipOne,ne]
    have flipG (z : Signs I) : G (e z)= -sign (z i)*w i+F z := by
      dsimp only [G]
      rw [past]
      cases h : z i <;> simp [e,flipOne,sign,h]
    have pair₂ (z : Signs I) : G z^2+G (e z)^2=2*(F z^2+(w i)^2) := by
      rw [flipG]; dsimp only [G]; cases h : z i <;> simp only [h,sign,Bool.false_eq_true,if_false,if_true] <;> ring
    have pair₄ (z : Signs I) : G z^4+G (e z)^4=2*(F z^4+(6*(w i)^2)*F z^2+(w i)^4) := by
      rw [flipG]; dsimp only [G]; cases h : z i <;> simp only [h,sign,Bool.false_eq_true,if_false,if_true] <;> ring
    have p₂ := congrArg (average (Ω:=Signs I)) (funext pair₂)
    have p₄ := congrArg (average (Ω:=Signs I)) (funext pair₄)
    simp only [sign_avg_add,sign_avg_scale,sign_avg_const] at p₂ p₄
    have reindex (n : ℕ) : average (fun z => G (e z)^n)=average (fun z => G z^n) := sign_avg_reindex e (fun z => (G z)^n)
    rw [reindex 2] at p₂
    rw [reindex 4] at p₄
    obtain ⟨m₂,m₄⟩ := ih
    change average (fun z => F z^2)=_ at m₂
    change average (fun z => F z^4)=_ at m₄
    simp only [sum_insert hi]
    change average (fun z => G z^2)=_ ∧ average (fun z => G z^4)=_
    exact ⟨by linarith only [p₂,m₂],by nlinarith only [p₄,m₂,m₄]⟩
end GTAll.Path
