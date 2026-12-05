import GTAll.DeadlinePhysicalRows
import GTAll.DeadlineWordTails

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Revealment GTAll.Path
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- eq:qc-modulus on the actual completed original histories at every single
fixed duration vector, environment and set of exact seeds. The center is the
explicit mass profile; increments may begin at any allowed rank. -/
theorem original_physical_modulus (M : Model V C) (g : Geometry M) (pos : ∀ v∈M.slow,0<M.threshold v)
    (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1) (f u v : ℕ) (room : u+v≤f)
    {p : ℝ} (hp : 0<p) (h1 : p<1) :
    let n := Fintype.card V
    let s := initial order ∅
    let D := randomEdges M.slow
    let I := PhysicalCell V f n
    let P := Measure.pi (fun _ : ↥D ⊕ I => coin p h1.le)
    let z (c : C) := (members M c).card
    let U (x : (↥D ⊕ I) → Bool) := wordColumns M (physicalWord M (liftFree D (fun e => x (.inl e))) f n s (fun i => x (.inr i)))
    let Z x h := (ordinaryMass z s.seen f (U x) h:ℝ)-expectedMass M s.seen p h
    (∫ x,(running (fun j => Z x (u+j)-Z x u) v)^2 ∂P)≤16*p*v*∑ c : C,(z c:ℝ)^3 := by
  let n := Fintype.card V
  let s := initial order (∅ : Finset C)
  let D := randomEdges M.slow
  let I := PhysicalCell V f n
  let P := Measure.pi (fun _ : ↥D ⊕ I => coin p h1.le)
  let z (c : C) := (members M c).card
  let A := (c : C) → Bits (Fin f × Fin (z c))
  let U (x : (↥D ⊕ I) → Bool) := wordColumns M (physicalWord M (liftFree D (fun e => x (.inl e))) f n s (fun i => x (.inr i)))
  let Q := Measure.pi (fun c : C => cube (fun _ : Fin f × Fin (z c) => p) (fun _ => ⟨hp,h1⟩))
  let F (x : A) h := ∑ c,if c∈s.seen ∨ columnTime f (z c) (x c)≤h then (z c:ℝ) else 0
  let Z (x : A) h := F x h-∫ y,F y h ∂Q
  let value (x : A) := (running (fun j => Z x (u+j)-Z x u) v)^2
  have law : P.map U=Q := (original_physical_row_laws M g pos f order uniq fixed (coin p h1.le)).1
  have mean (h : ℕ) (hf : h≤f) : (∫ x,F x h ∂Q)=expectedMass M s.seen p h := exact_column_mean f h hf z s.seen hp h1
  have mass (x : A) (h : ℕ) : (ordinaryMass z s.seen f x h:ℝ)=F x h := by
    simp only [ordinaryMass,F,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  have increment (x : A) (j : ℕ) (jv : j≤v) :
    (ordinaryMass z s.seen f x (u+j):ℝ)-expectedMass M s.seen p (u+j)-
      ((ordinaryMass z s.seen f x u:ℝ)-expectedMass M s.seen p u)=Z x (u+j)-Z x u := by
    simp only [Z,mass,mean _ (show u+j≤f by omega),mean _ (show u≤f by omega)]
  have ident (x : A) :
      (running (fun j => (ordinaryMass z s.seen f x (u+j):ℝ)-expectedMass M s.seen p (u+j)-
        ((ordinaryMass z s.seen f x u:ℝ)-expectedMass M s.seen p u)) v)^2=value x := by
    apply congrArg (fun t : ℝ => t^2)
    have cong (h : ℕ) (hv : h≤v) : running (fun j => (ordinaryMass z s.seen f x (u+j):ℝ)-expectedMass M s.seen p (u+j)-
          ((ordinaryMass z s.seen f x u:ℝ)-expectedMass M s.seen p u)) h=running (fun j => Z x (u+j)-Z x u) h := by
      induction h with
      | zero => simp only [running,increment x 0 (Nat.zero_le _)]
      | succ h ih => simp only [running,ih (by omega),increment x (h+1) hv]
    exact cong v le_rfl
  have main := column_modulus f z s.seen u v room hp h1
  change (∫ x, (running (fun j => (ordinaryMass z s.seen f (U x) (u+j):ℝ)-expectedMass M s.seen p (u+j)-
        ((ordinaryMass z s.seen f (U x) u:ℝ)-expectedMass M s.seen p u)) v)^2 ∂P)≤_
  simp_rw [ident]
  rw [←integral_map (measurable_of_countable U).aemeasurable (measurable_of_countable value).aestronglyMeasurable,law]
  exact main

end GTAll.Service
