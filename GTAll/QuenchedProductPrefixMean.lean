import GTAll.QuenchedSurvivalRowMartingale
import Mathlib.MeasureTheory.Integral.Pi
namespace GTAll.Quenched
open Finset MeasureTheory Set GTAll.Energy GTAll.Revealment

/-- A coordinatewise martingale identity transfers through each product
prefix fiber, even when the fiber has zero product mass. -/
private noncomputable def genericProduct {C : Type*} [Fintype C] {A : C → Type*}
    (f : ∀ j,A j → ℝ) (x : ∀ j,A j) := ∏ j,f j (x j)

theorem product_prefix_integral_eq {C : Type*} [Fintype C] {A : C → Type*}
    [∀ i,MeasurableSpace (A i)] (P : ∀ i,Measure (A i)) [∀ i,IsFiniteMeasure (P i)]
    (E : ∀ i,Set (A i)) (g h : ∀ i,A i → ℝ)
    (row : ∀ i,(∫ x in E i,g i x ∂P i)=∫ x in E i,h i x ∂P i) (i : C) :
    (∫ x in Set.univ.pi E,g i (x i) ∂Measure.pi P)=∫ x in Set.univ.pi E,h i (x i) ∂Measure.pi P := by
  classical
  let Q j := (P j).restrict (E j)
  have fac (f : ∀ j,A j → ℝ) :
      (∫ x,genericProduct f x ∂Measure.pi Q)=∏ j,∫ y,f j y ∂Q j := by
    letI (j : C) : MeasureSpace (A j) := ⟨Q j⟩
    letI (j : C) : SigmaFinite (volume : Measure (A j)) := by change SigmaFinite (Q j); dsimp only [Q]; infer_instance
    exact integral_fintype_prod_eq_prod C f
  let embed (f : ∀ j,A j → ℝ) (j : C) (a : A j) := if j=i then f j a else 1
  have id (f : ∀ j,A j → ℝ) (x : ∀ j,A j) : genericProduct (embed f) x=f i (x i) := by
    simp [genericProduct,embed]
  rw [Measure.restrict_pi_pi,←show (fun x : ∀ j,A j => genericProduct (embed g) x)=(fun x => g i (x i)) from funext (id g),
    ←show (fun x : ∀ j,A j => genericProduct (embed h) x)=(fun x => h i (x i)) from funext (id h),fac,fac]
  apply prod_congr rfl
  intro j _
  by_cases eq : j=i
  · simpa only [embed,if_pos eq] using row j
  · simp only [embed,if_neg eq]

/-- Conditional first-moment identity for the entire heterogeneous field
on the exact vector of capped component-entry times. Seeded components
may have coefficient zero. -/
theorem normalized_columns_prefix_mean {C : Type*} [Fintype C] (z : C → ℕ) (a : C → ℝ)
    (f u v : ℕ) (uv : u≤v) (vf : v≤f) {p : ℝ} (hp : 0<p) (p1 : p<1) (k : C → ℕ) :
    let P c := cube (fun _ : Fin f × Fin (z c) => p) (fun _ => ⟨hp,p1⟩)
    let E c := {x | min (columnTime f (z c) x) (u+1)=k c}
    let X h (x : ∀ c,Bits (Fin f × Fin (z c))) := ∑ c,a c*
      normalizedEntry p (z c) h (if columnTime f (z c) (x c)≤h then 1 else 0)
    (∫ x in Set.univ.pi E,X v x ∂Measure.pi P)=∫ x in Set.univ.pi E,X u x ∂Measure.pi P := by
  intro P E X
  let Y (h : ℕ) (c : C) (x : Bits (Fin f × Fin (z c))) := normalizedEntry p (z c) h
    (if columnTime f (z c) x≤h then 1 else 0)
  have row (c) : (∫ x in E c,Y v c x ∂P c)=∫ x in E c,Y u c x ∂P c :=
    normalized_column_prefix_mean f (z c) u v uv vf hp p1 (k c)
  simp only [X,integral_finset_sum _ (fun _ _ => Integrable.of_finite),integral_const_mul]
  exact sum_congr rfl (fun c _ => congrArg (fun val => a c*val) (product_prefix_integral_eq P E (Y v) (Y u) row c))
end GTAll.Quenched
