import GTAll.QuenchedProductPrefixMean
import GTAll.QuenchedPrefixGainTransfer
namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Path GTAll.Energy GTAll.Revealment
open Classical

private theorem running_congr_through (f g : ℕ → ℝ) (t : ℕ) (eq : ∀ j≤t,f j=g j) :
    running f t=running g t := by
  induction t with
  | zero => simp only [running,eq 0 le_rfl]
  | succ t ih => simp only [running,ih (fun j hj => eq j (by omega)),eq (t+1) le_rfl]

private theorem gain_congr_through (f g : ℕ → ℝ) (t : ℕ) (eq : ∀ j≤t,f j=g j) :
    runningGain f t=runningGain g t := by
  cases t with
  | zero => simp only [runningGain,eq 0 le_rfl]
  | succ t => rw [runningGain,runningGain,running_congr_through _ _ _ eq,
      running_congr_through f g t (fun j hj => eq j (by omega))]

/-- Unconditional Doob L² on every physical service strip for the
heterogeneous normalized component field, with no independence
assumption about the chosen stopping rank. -/
theorem normalized_columns_maximal {C : Type*} [Fintype C] (z : C → ℕ) (a : C → ℝ)
    (f u v : ℕ) (room : u+v≤f) {p : ℝ} (hp : 0<p) (p1 : p<1) :
    let Q c := cube (fun _ : Fin f × Fin (z c) => p) (fun _ => ⟨hp,p1⟩)
    let T (x : ∀ c,Bits (Fin f × Fin (z c))) (c : C) := columnTime f (z c) (x c)
    let field (t : ℕ) (k : C → ℕ) := ∑ c,a c*normalizedEntry p (z c) t (if k c≤t then 1 else 0)
    let X x j := field (u+j) (T x)-field u (T x)
    (∫ x,(running (X x) v)^2 ∂Measure.pi Q)≤4*∫ x,(X x v)^2 ∂Measure.pi Q := by
  intro Q T field X
  let P := Measure.pi Q
  let A := ∀ c,Bits (Fin f × Fin (z c))
  apply running_second_moment P X v
  intro j jv
  let tag (x : A) (c : C) := min (T x c) (u+j+1)
  let diff (k : C → ℕ) (i : ℕ) := field (u+i) k-field u k
  have observed (x : A) (i : ℕ) (hi : i≤j) : diff (tag x) i=X x i := by
    have test (t : ℕ) (ht : t≤u+j) : field t (tag x)=field t (T x) := by
      apply sum_congr rfl
      intro c _
      have e : tag x c≤t ↔ T x c≤t := by dsimp only [tag]; omega
      simp only [e]
    exact congrArg₂ (·-·) (test _ (by omega)) (test _ (by omega))
  let gain k := runningGain (diff k) j
  have ga (x : A) : gain (tag x)=runningGain (X x) j := gain_congr_through _ _ _ (observed x)
  have same (k : C → ℕ) : (∫ x in {x | tag x=k},diff (tag x) j ∂P)=∫ x in {x | tag x=k},X x v ∂P := by
    let E c := {y : Bits (Fin f × Fin (z c)) | min (columnTime f (z c) y) (u+j+1)=k c}
    have eq : {x : A | tag x=k}=Set.univ.pi E := by
      ext x
      change tag x=k ↔ ∀ c∈(Set.univ : Set C),x c∈E c
      exact ⟨fun e c _ => congrFun e c,fun e => funext (fun c => e c trivial)⟩
    simp_rw [observed _ j le_rfl]
    rw [eq]
    dsimp only [X]
    rw [integral_sub Integrable.of_finite Integrable.of_finite,integral_sub Integrable.of_finite Integrable.of_finite]
    exact congrArg (fun val => val-∫ x in Set.univ.pi E,field u (T x) ∂P)
      (normalized_columns_prefix_mean z a f (u+j) (u+v) (by omega) room hp p1 k).symm
  have paid := finite_prefix_gain_transfer P tag (fun k => diff k j) (fun x => X x v) same
    gain (fun k => running_gain_nonneg (diff k) j)
  simpa only [ga,observed _ j le_rfl] using paid
end GTAll.Quenched
