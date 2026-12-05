import GTAll.ReferenceClippedRankStrip
import GTAll.ReferenceStripMomentPrice
namespace GTAll.Service
open Real Set Finset MeasureTheory GTAll.Quenched GTAll.Revealment GTAll.Path GTAll.Marks
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- The centered original word on the clipped strip, in the printed
noise units. The only coefficient-size test at a rank is at the real
center. The rest of the strip is controlled by the retained derivative. -/
theorem original_clipped_reference_moment (M : Model V C) (geo : Geometry M)
    (pos : ∀ v∈M.slow,0<M.threshold v) (order : List (C×V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ v∈order,M.component v.2=some v.1)
    {n d q B ℓ F A T U m s b t : ℝ} (np : 0<n) (dp : 0<d) (p1 : d/n<1)
    (qp : 0<q) (q1 : q≤1) (bn : 0≤B) (lg : 1≤ℓ) (An : 0≤A) (Tn : 0≤T) (Un : 0≤U)
    (mn : 0≤m) (mc : m≤d^2/n) (sn : 0≤s) (sc : s≤U*d) (tn : 0≤t)
    (cub : (∑ c : C,((members M c).card:ℝ)^3)≤T*n*d^2) :
    let H := B*n/d^4
    let Δ := H/ℓ^2
    let w := sqrt (n/(q*d^3))
    let α (h : ℝ) := m*retainedMass s b t h
    let f := ⌊H⌋₊
    let u := ⌊F-max Δ 1⌋₊
    let v := min f ⌈F+max Δ 1⌉₊-u
    let S := initial order ∅
    let cells := randomEdges M.slow
    let I := PhysicalCell V f (Fintype.card V)
    let P := Measure.pi (fun _ : ↥cells ⊕ I => coin (d/n) p1.le)
    let col (x : ↥cells ⊕ I → Bool) := wordColumns M
      (physicalWord M (liftFree cells (fun e => x (.inl e))) f (Fintype.card V) S (fun i => x (.inr i)))
    let z (c : C) := (members M c).card
    let Z x h := (ordinaryMass z S.seen f (col x) h:ℝ)-expectedMass M S.seen (d/n) h
    F∈Icc 0 H → 1≤Δ → 0≤s-t*H → |α F|≤A/d →
    (∫ x,(running (fun j => α (u+j:ℕ)*Z x (u+j)-α F*Z x ⌊F⌋₊) v)^2 ∂P)/w^2 ≤
      (128*(A+2*U*B)^2*4+32*(2*U*B)^2)*B*T/ℓ^2 := by
  intro H Δ w α f u v S cells I P col z Z fc wide slope anchor
  obtain ⟨room,ua,av,length,radius⟩ := clipped_reference_rank_strip fc wide
  have lp : 0<ℓ := zero_lt_one.trans_le lg
  have Hn : 0≤H := fc.1.trans fc.2
  let D := 2*U*B/(d*ℓ^2)
  have variation (j : ℕ) (hj : j≤v) : |α (u+j:ℕ)-α F|≤D := by
    have inside : ((u+j:ℕ):ℝ)≤H := (Nat.cast_le.mpr ((Nat.add_le_add_left hj u).trans room)).trans (Nat.floor_le Hn)
    have calc₁ := retained_coefficient_variation (b:=b) mn tn slope fc ⟨Nat.cast_nonneg _,inside⟩
    apply calc₁.trans
    have cap := mul_le_mul (mul_le_mul mc sc sn (div_nonneg (sq_nonneg _) np.le)) (radius j hj)
      (abs_nonneg _) (by positivity)
    exact cap.trans_eq (by dsimp only [D,Δ,H]; field_simp; ring)
  have priceD : D≤2*U*B/d := by
    rw [show D=(2*U*B/d)/ℓ^2 by dsimp only [D]; ring]
    exact div_le_self (by positivity) (one_le_pow₀ lg)
  have bound (j : ℕ) (hj : j≤v) : |α (u+j:ℕ)|≤(A+2*U*B)/d := by
    calc
      _ = |(α (u+j:ℕ)-α F)+α F| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le .. 
      _ ≤ 2*U*B/d+A/d := add_le_add ((variation j hj).trans priceD) anchor
      _ = _ := by ring
  have raw := original_projected_strip_modulus M geo pos order uniq fixed f u v ⌊F⌋₊ room ua av
    (div_pos dp np) p1 (fun h => α h) (α F) ((A+2*U*B)/d) D bound variation
  have est := reference_strip_moment_price (C:=A+2*U*B) (D:=2*U*B) (V:=4) np dp qp q1 bn lg
    (by norm_num) Tn (by positivity : 0≤(A+2*U*B)/d) (by dsimp only [D]; positivity : 0≤D)
    (Nat.cast_nonneg v) (Nat.cast_nonneg f) (sum_nonneg (fun c _ => pow_nonneg (Nat.cast_nonneg (members M c).card) 3))
    cub le_rfl le_rfl (by convert length using 1; dsimp only [Δ,H]; ring) (Nat.floor_le Hn)
  exact (div_le_div_of_nonneg_right raw (sq_nonneg w)).trans est
end GTAll.Service
