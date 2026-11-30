import GTAll.PrescribedTheorem

namespace GTAll.Prescribed
open Set

/-- Deterministic comparison used in the positive-deficit Gaussian window.
The deterministic drift reaches zero at s₀ and is bounded below by the
quadratic barrier everywhere. On the local interval only the oscillation of
A matters. Beyond that interval its absolute global bound is affordable. -/
theorem localized_gaussian_minimum {s₀ δ H M L E x : ℝ} {I : Set ℝ}
    (Y A D : ℝ → ℝ) (center : s₀∈I) (zero : D s₀=0)
    (δn : 0≤δ) (Hn : 0≤H) (Ln : 0≤L) (margin : 2*M≤H*δ^2)
    (drift : ∀ s∈I,H*(s-s₀)^2≤D s) (global : ∀ s∈I,|A s|≤M)
    (localOsc : ∀ s∈I,|s-s₀|≤δ → |A s-A s₀|≤L)
    (rem : ∀ s∈I,|Y s-(x+D s+A s)|≤E) :
    |sInf (Y '' I)-(x+A s₀)|≤L+E := by
  have low s (mem : s∈I) : x+A s₀-(L+E)≤Y s := by
    have e := (abs_le.mp (rem s mem)).1
    by_cases near : |s-s₀|≤δ
    · have d := (mul_nonneg Hn (sq_nonneg (s-s₀))).trans (drift s mem)
      have osc := (abs_le.mp (localOsc s mem near)).1
      linarith only [osc,e,d]
    · have sq := pow_le_pow_left₀ δn (le_of_not_ge near) 2
      rw [sq_abs] at sq
      have large := margin.trans ((mul_le_mul_of_nonneg_left sq Hn).trans (drift s mem))
      have left := (abs_le.mp (global s mem)).1
      have right := (abs_le.mp (global s₀ center)).2
      linarith only [large,left,right,e,Ln]
  have bounded : BddBelow (Y '' I) := ⟨_,fun _ ⟨s,mem,eq⟩ => eq ▸ low s mem⟩
  have attained : Y s₀∈Y '' I := mem_image_of_mem Y center
  have lower := le_csInf ⟨_,attained⟩ (show ∀ u∈Y '' I,x+A s₀-(L+E)≤u from
    fun _ ⟨s,mem,eq⟩ => eq ▸ low s mem)
  have top := csInf_le bounded attained
  have atCenter := (abs_le.mp (rem s₀ center)).2
  rw [zero,add_zero] at atCenter
  exact abs_le.mpr ⟨by linarith only [lower],by linarith only [top,atCenter,Ln]⟩

end GTAll.Prescribed
