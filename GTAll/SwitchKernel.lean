import GTAll.SwitchAccept
import Mathlib.Algebra.BigOperators.Expect

namespace GTAll.Enumeration
open Finset
open scoped BigOperators
open scoped Classical
set_option autoImplicit false

/-- Uniform expectation over a nonempty finite set, written so that the
    fibre weights and their denominators stay visible. -/
noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) := (∑ x,f x)/(Fintype.card α:ℝ)

private theorem avg_first {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (g : α → ℝ) :
    average (fun p : α × β => g p.1)=average g := by
  unfold average
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum]
  have bp : 0<(Fintype.card β:ℝ) := by positivity
  by_cases a : (Fintype.card α:ℝ)=0
  · simp [a]
  · field_simp; ring

private theorem avg_second {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] (g : β → ℝ) :
    average (fun p : α × β => g p.2)=average g := by
  unfold average
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have ap : 0<(Fintype.card α:ℝ) := by positivity
  by_cases b : (Fintype.card β:ℝ)=0
  · simp [b]
  · field_simp; ring

theorem average_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (g : β → ℝ) :
    average (fun x => g (e x))=average g := by
  unfold average
  rw [e.sum_comp, Fintype.card_congr e]

/-- One-step total-variation estimate, in the bounded-test-function form
    needed for the induction over adaptive histories. -/
theorem switch_kernel {E : Type*} [Fintype E] [DecidableEq E]
    (x : E) (H : Finset (Perfect E)) (S : Finset E) (hH : H.Nonempty) (hS : S.Nonempty)
    (none : x∉S) (stays : ∀ f∈H,f.val x∈S) (b : ℕ)
    (rejections : ∀ f∈H,(S.filter (fun y => force x y f∉H)).card≤b)
    (g : E → ℝ) (range : ∀ y∈S,g y∈Set.Icc 0 1) :
    |average (fun f : ↥H => g (f.val.val x))-average (fun y : ↥S => g y.val)|≤(b:ℝ)/S.card := by
  classical
  haveI : Nonempty ↥H := ⟨⟨hH.choose,hH.choose_spec⟩⟩
  haveI : Nonempty ↥S := ⟨⟨hS.choose,hS.choose_spec⟩⟩
  let π := rejectionEquiv x H S none stays
  let F := fun p : ↥H × ↥S => g (p.1.val.val x)
  let G := fun p : ↥H × ↥S => g p.2.val
  let reject := fun (f : ↥H) (y : ↥S) => if force x y.val f.val∈H then (0:ℝ) else 1
  have distance (p : ↥H × ↥S) : |F (π p)-G p|≤reject p.1 p.2 := by
    rcases p with ⟨f,y⟩
    have xy : x≠y.val := fun e => none (e ▸ y.property)
    by_cases ok : force x y.val f.val∈H
    · simp [F,G,π,rejectionEquiv,reject,ok,force_sets xy]
    · have same : π (f,y)=(f,y) := by change (if _ : force x y.val f.val∈H then _ else (f,y))=_; rw [dif_neg ok]
      rw [same]; simp only [F,G,reject,ok,ite_false]
      have a := range _ (stays _ f.property)
      have z := range _ y.property
      exact abs_le.mpr ⟨by linarith [a.1,z.2],by linarith [a.2,z.1]⟩
  have row (f : ↥H) : ∑ y : ↥S,reject f y≤(b:ℝ) := by
    rw [Finset.sum_coe_sort S (fun y => if force x y f.val∈H then (0:ℝ) else 1)]
    have c := rejections f.val f.property
    simp only [←ite_not (force x _ f.val∈H) (1:ℝ) 0,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast c
  have total : (∑ p : ↥H × ↥S,|F (π p)-G p|)≤H.card*b := by
    apply (sum_le_sum (fun p _ => distance p)).trans
    rw [Fintype.sum_prod_type]
    simpa using sum_le_sum (s:=univ) (g:=fun _ : ↥H => (b:ℝ)) (fun f _ => row f)
  have err := (abs_sum_le_sum_abs (fun p : ↥H × ↥S => F (π p)-G p) univ).trans total
  have Hp : 0<(H.card:ℝ) := by exact_mod_cast card_pos.mpr hH
  have Sp : 0<(S.card:ℝ) := by exact_mod_cast card_pos.mpr hS
  rw [←avg_first (β:=↥S) (fun f : ↥H => g (f.val.val x)),←avg_second (α:=↥H) (fun y : ↥S => g y.val)]
  change |average F-average G|≤_
  rw [←average_equiv π F,average,average,←sub_div,←sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (↥H × ↥S))),
    Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Nat.cast_mul]
  apply (div_le_div_of_nonneg_right err (mul_nonneg Hp.le Sp.le)).trans_eq
  field_simp; ring

end GTAll.Enumeration
