import GTAll.ReferenceOriginalAnchoredModulus
import GTAll.QueueOriginalCenteredColumn
import GTAll.DeadlineStationaryCurve

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Revealment GTAll.Path
open Classical
set_option maxHeartbeats 800000

/-- Retained coefficient variation at a real center, including the part
of a strip above the center. The slope bound applies to the whole segment. -/
theorem retained_coefficient_variation {M s b t F h H : ℝ} (Mn : 0≤M) (tn : 0≤t)
    (slope : 0≤s-t*H) (fc : F∈Set.Icc 0 H) (hc : h∈Set.Icc 0 H) :
    |M*retainedMass s b t h-M*retainedMass s b t F|≤M*s*|h-F| := by
  let v := s-t*(h+F)/2
  have lo : 0≤v := by
    dsimp only [v]; nlinarith only [slope,mul_le_mul_of_nonneg_left hc.2 tn,mul_le_mul_of_nonneg_left fc.2 tn]
  have hi : v≤s := by dsimp only [v]; nlinarith only [mul_nonneg tn hc.1,mul_nonneg tn fc.1]
  rw [show M*retainedMass s b t h-M*retainedMass s b t F=M*v*(h-F) by dsimp only [retainedMass,v]; ring,
    abs_mul,abs_of_nonneg (mul_nonneg Mn lo)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi Mn) (abs_nonneg _)

/-- Projected increments, including the coefficient change from an integer
rank to the real center. This is the second moment on the original cells at
fixed environment, seed set and durations, for arbitrary deterministic coefficients. -/
theorem original_projected_strip_modulus {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]
    (M : Model V C) (g : Geometry M) (pos : ∀ v∈M.slow,0<M.threshold v)
    (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1) (f u v a : ℕ) (room : u+v≤f) (ua : u≤a) (av : a≤u+v)
    {p : ℝ} (hp : 0<p) (h1 : p<1) (α : ℕ → ℝ) (β A D : ℝ)
    (bound : ∀ j≤v, |α (u+j)|≤A) (variation : ∀ j≤v, |α (u+j)-β|≤D) :
    let n := Fintype.card V
    let s := initial order ∅
    let cells := randomEdges M.slow
    let I := PhysicalCell V f n
    let P := Measure.pi (fun _ : ↥cells ⊕ I => coin p h1.le)
    let z (c : C) := (members M c).card
    let U (x : (↥cells ⊕ I) → Bool) := wordColumns M (physicalWord M (liftFree cells (fun e => x (.inl e))) f n s (fun i => x (.inr i)))
    let Z x h := (ordinaryMass z s.seen f (U x) h:ℝ)-expectedMass M s.seen p h
    (∫ x,(running (fun j => α (u+j)*Z x (u+j)-β*Z x a) v)^2 ∂P)≤
      (128*A^2*v+32*D^2*f)*p*∑ c : C,(z c:ℝ)^3 := by
  intro n s cells I P z U Z
  let B x := running (fun j => Z x (u+j)-Z x a) v
  let G x := running (Z x) f
  let Y x := running (fun j => α (u+j)*Z x (u+j)-β*Z x a) v
  let W := ∑ c : C,(z c:ℝ)^3
  have an := (abs_nonneg _).trans (bound 0 (Nat.zero_le v))
  have dn := (abs_nonneg _).trans (variation 0 (Nat.zero_le v))
  have path (x) : Y x≤A*B x+D*G x := by
    obtain ⟨j,hj,id⟩ := running_attained (fun j => α (u+j)*Z x (u+j)-β*Z x a) v
    change running _ _≤_
    rw [id,show α (u+j)*Z x (u+j)-β*Z x a=
      α (u+j)*(Z x (u+j)-Z x a)+(α (u+j)-β)*Z x a by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (bound j hj) (le_running (fun i => Z x (u+i)-Z x a) hj) (abs_nonneg _) an)
      (mul_le_mul (variation j hj) (le_running (Z x) (av.trans room)) (abs_nonneg _) dn)
  have point (x) : (Y x)^2≤(2*A^2)*(B x)^2+(2*D^2)*(G x)^2 := by
    have sq := pow_le_pow_left₀ (running_nonneg _ _) (path x) 2
    nlinarith only [sq,sq_nonneg (A*B x-D*G x)]
  have b : (∫ x,(B x)^2 ∂P)≤64*p*v*W := original_anchored_component_modulus M g pos order uniq fixed f u v a room ua av hp h1
  have gg : (∫ x,(G x)^2 ∂P)≤16*p*f*W := original_centered_column_square M g pos order uniq fixed f hp h1
  calc _ ≤ ∫ x,((2*A^2)*(B x)^2+(2*D^2)*(G x)^2) ∂P :=
            integral_mono Integrable.of_finite Integrable.of_finite point
       _ = (2*A^2)*(∫ x,(B x)^2 ∂P)+(2*D^2)*(∫ x,(G x)^2 ∂P) := by
            rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,integral_const_mul]
       _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left b (by positivity : 0≤2*A^2))
             (mul_le_mul_of_nonneg_left gg (by positivity : 0≤2*D^2))).trans_eq (by dsimp only [W]; ring)
end GTAll.Service
