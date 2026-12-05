import GTAll.QueueOriginalModulus
import GTAll.PathGrid

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Revealment GTAll.Path
open Classical

/-- Recenter a running maximum on any interior member of the same
integer strip, including both endpoints. -/
theorem strip_running_recenter (Z : ℕ → ℝ) (u v a : ℕ) (ua : u≤a) (av : a≤u+v) :
    running (fun j => Z (u+j)-Z a) v≤2*running (fun j => Z (u+j)-Z u) v := by
  obtain ⟨j,jv,eq⟩ := running_attained (fun j => Z (u+j)-Z a) v
  let W j := Z (u+j)-Z u
  have first := le_running W jv
  have second := le_running W (show a-u≤v by omega)
  have val : W (a-u)=Z a-Z u := by dsimp only [W]; rw [Nat.add_sub_of_le ua]
  rw [val] at second
  rw [eq,show Z (u+j)-Z a=W j-(Z a-Z u) by dsimp only [W]; ring]
  exact (abs_sub _ _).trans (by linarith only [first,second])

/-- The local second moment in the proof of qc-reference at any
interior anchor, under the actual original-edge and completion law.
The bound is uniform in every fixed duration, seed and environment. -/
theorem original_anchored_component_modulus {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]
    (M : Model V C) (g : Geometry M) (pos : ∀ v∈M.slow,0<M.threshold v)
    (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1) (f u v a : ℕ) (room : u+v≤f) (ua : u≤a) (av : a≤u+v)
    {p : ℝ} (hp : 0<p) (h1 : p<1) :
    let n := Fintype.card V
    let s := initial order ∅
    let D := randomEdges M.slow
    let I := PhysicalCell V f n
    let P := Measure.pi (fun _ : ↥D ⊕ I => coin p h1.le)
    let z (c : C) := (members M c).card
    let U (x : (↥D ⊕ I) → Bool) := wordColumns M (physicalWord M (liftFree D (fun e => x (.inl e))) f n s (fun i => x (.inr i)))
    let Z x h := (ordinaryMass z s.seen f (U x) h:ℝ)-expectedMass M s.seen p h
    (∫ x,(running (fun j => Z x (u+j)-Z x a) v)^2 ∂P)≤64*p*v*∑ c : C,(z c:ℝ)^3 := by
  intro n s D I P z U Z
  let B x := running (fun j => Z x (u+j)-Z x u) v
  have bound := original_physical_modulus M g pos order uniq fixed f u v room hp h1
  change (∫ x,(B x)^2 ∂P)≤16*p*v*∑ c : C,(z c:ℝ)^3 at bound
  calc _ ≤ ∫ x,4*(B x)^2 ∂P := by
            apply integral_mono Integrable.of_finite Integrable.of_finite
            intro x
            exact (pow_le_pow_left₀ (running_nonneg _ _) (strip_running_recenter (Z x) u v a ua av) 2).trans_eq (by dsimp only [B]; ring)
       _ = 4*∫ x,(B x)^2 ∂P := integral_const_mul 4 _
       _ ≤ _ := (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)
end GTAll.Service
