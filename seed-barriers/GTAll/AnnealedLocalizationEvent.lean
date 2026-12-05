import GTAll.AnnealedMinimumSandwich
import GTAll.AnnealedGlobalPrice

namespace GTAll.ERCenter
open Filter Finset MeasureTheory GTAll.Marks GTAll.HitTimes GTAll.Rows

/-- If one realized path does not have a minimum within D+E of the
one-rank approximation, it violates a true global or local noise bound. -/
theorem bad_minimum_in_noise_union {Ω : Type*} (H k u v : ℕ) (hk : k≤H)
    (mean shift : ℕ → ℝ) (Z : ℕ → Ω → ℝ) (center D E G : ℝ)
    (atK : mean k=0) (non : ∀ t≤H,0≤mean t) (ep : 0≤E)
    (price : ∀ t≤H,|shift t-center|≤D)
    (outside : ∀ t≤H,¬(u≤t ∧ t≤u+v) → 2*G≤mean t) :
    let F := fun t w => mean t+shift t+Z t w
    {w | ¬∃ j≤H,(∀ t≤H,F j w≤F t w) ∧ |F j w-(center+Z k w)|≤D+E} ⊆
      {w | ∃ t≤H,G< |Z t w|} ∪ {w | ∃ t : ℕ,u≤t ∧ t≤u+v ∧ E< |Z t w-Z k w|} := by
  intro F w bad
  by_contra h
  have global (t : ℕ) (ht : t≤H) : |Z t w|≤G := le_of_not_gt (fun fail => h (Or.inl ⟨_,ht,fail⟩))
  have local' (t : ℕ) (_ : t≤H) (zone : u≤t ∧ t≤u+v) : |Z t w-Z k w|≤E :=
    le_of_not_gt (fun fail => h (Or.inr ⟨_,zone.1,zone.2,fail⟩))
  exact bad (early_minimum_sandwich H k _ mean shift (fun t => Z t w) center D E G hk atK non ep price global local' outside)

/-- Endpoints for a centered integer strip intersected with the physical
early interval. Points outside are genuinely farther than the floor of
the chosen real radius, including when the center is near either end. -/
theorem clipped_rank_strip (H k : ℕ) (hk : k≤H) (R : ℝ) (rp : 0≤R) :
    let u := k-⌊R⌋₊
    let right := min H (k+⌊R⌋₊)
    let v := right-u
    u≤k ∧ k≤u+v ∧ u+v≤H ∧ (v:ℝ)≤2*R ∧
      ∀ t≤H,¬(u≤t ∧ t≤u+v) → R< |(t:ℝ)-k| := by
  intro u right v
  have lo : u≤k := Nat.sub_le _ _
  have hi : k≤right := le_min hk (Nat.le_add_right _ _)
  have eq : u+v=right := Nat.add_sub_of_le (lo.trans hi)
  have rightCap : right≤k+⌊R⌋₊ := min_le_right _ _
  have size : v≤2*⌊R⌋₊ := by dsimp only [v,u] at *; omega
  have width : (v:ℝ)≤2*(⌊R⌋₊:ℝ) := by exact_mod_cast size
  rw [eq]
  refine ⟨lo,hi,min_le_left _ _,width.trans (mul_le_mul_of_nonneg_left (Nat.floor_le rp) (by norm_num)),?_⟩
  intro t ht bad
  have low := Nat.lt_floor_add_one R
  by_cases below : t<u
  · have gap : ⌊R⌋₊+1+t≤k := by dsimp only [u] at below; omega
    have gap' : (⌊R⌋₊:ℝ)+1+t≤k := by exact_mod_cast gap
    exact lt_of_lt_of_le (by linarith only [low,gap'] : R<(k:ℝ)-t) (by rw [abs_sub_comm]; exact le_abs_self _)
  · have gt : right<t := lt_of_not_ge (fun h => bad ⟨le_of_not_gt below,h⟩)
    have gap : k+⌊R⌋₊+1≤t := by dsimp only [right] at gt; omega
    have gap' : (k:ℝ)+(⌊R⌋₊:ℝ)+1≤t := by exact_mod_cast gap
    exact lt_of_lt_of_le (by linarith only [low,gap'] : R<(t:ℝ)-k) (le_abs_self _)

end GTAll.ERCenter
