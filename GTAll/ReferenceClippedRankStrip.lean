import GTAll.ReferenceActualWordMinimum
namespace GTAll.Quenched
open Real

/-- Length, center inclusion and radius for the clipped integer strip
in the actual minimum estimate. The center may be at either endpoint. -/
theorem clipped_reference_rank_strip {F H Δ : ℝ} (fc : F∈Set.Icc 0 H) (wide : 1≤Δ) :
    let f := ⌊H⌋₊
    let u := ⌊F-max Δ 1⌋₊
    let v := min f ⌈F+max Δ 1⌉₊-u
    u+v≤f ∧ u≤⌊F⌋₊ ∧ ⌊F⌋₊≤u+v ∧ (v:ℝ)≤4*Δ ∧
    ∀ j≤v,|(u+j:ℕ)-F|≤2*Δ := by
  intro f u v
  have dn : 0≤Δ := zero_le_one.trans wide
  have left : u≤⌊F⌋₊ := Nat.floor_mono (sub_le_self F (le_max_left Δ 1 |>.trans' dn))
  have lower : F-Δ-1≤(u:ℝ) := by
    simpa only [u,max_eq_left wide] using (Nat.sub_one_lt_floor (F-Δ)).le
  have cap : ⌊F⌋₊≤min f ⌈F+max Δ 1⌉₊ := by
    apply le_min (Nat.floor_mono fc.2)
    exact_mod_cast (Nat.floor_le fc.1).trans ((le_add_of_nonneg_right (dn.trans (le_max_left _ _))).trans (Nat.le_ceil _))
  have endEq : u+v=min f ⌈F+max Δ 1⌉₊ := Nat.add_sub_of_le (left.trans cap)
  have upper : ((u+v:ℕ):ℝ)≤F+Δ+1 := by
    rw [endEq,max_eq_left wide]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.ceil_lt_add_one (add_nonneg fc.1 dn)).le
  refine ⟨endEq.trans_le (min_le_left _ _),left,cap.trans_eq endEq.symm,?_,?_⟩
  · rw [Nat.cast_add] at upper
    linarith only [lower,upper,wide]
  · intro j hj
    have hi := (Nat.cast_le.mpr (Nat.add_le_add_left hj u) : ((u+j:ℕ):ℝ)≤((u+v:ℕ):ℝ)).trans upper
    rw [Nat.cast_add] at hi ⊢
    apply abs_le.mpr
    constructor <;> linarith only [lower,hi,wide,Nat.cast_nonneg (α:=ℝ) j]
end GTAll.Quenched
