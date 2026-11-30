import GTAll.ReferenceWholeHorizonCurvature
import GTAll.RetainedCenterExistence

namespace GTAll.Quenched
open Finset Set
set_option maxHeartbeats 800000

/-- A noninteger stationary rank costs at most half the upper curvature coefficient
when the retained queue is sampled at its floor. The shifted budget and the
constant multiplier of the reference noise are evaluated at their distinct ranks. -/
theorem integer_retained_minimum {L M s γ t H k F m a Δ : ℝ}
    (center : RetainedCenter L M s γ t H k F) (stationary : M*retainedMass s (γ*k) t F*(s-t*F)=1) (Mn : 0≤M) (tn : 0≤t)
    (mn : 0≤m) (slope : m≤s-t*H) (mass : 0≤retainedMass s (γ*k) t F)
    (curve : t*retainedMass s (γ*k) t F≤m^2/2) (dn : 0≤Δ)
    (Q Z : ℕ → ℝ) (R D E G : ℝ) (en : 0≤E)
    (residual : ∀ j≤⌊H⌋₊, |Q j-(retainedQueue (L*a) M s (γ*a) t j+
      M*retainedMass s (γ*a) t j*Z j)|≤R)
    (shift : ∀ j≤⌊H⌋₊, |(a-k)*(L+γ*M*retainedMass s (γ*k) t j-1)+
      M*γ^2*(a-k)^2/2|≤D)
    (global : ∀ j≤⌊H⌋₊, |M*retainedMass s (γ*a) t j*Z j|≤G)
    (anchor : |M*retainedMass s (γ*a) t F*Z ⌊F⌋₊|≤G)
    (localOsc : ∀ j≤⌊H⌋₊, |(j:ℝ)-F|≤max Δ 1 →
      |M*retainedMass s (γ*a) t j*Z j-M*retainedMass s (γ*a) t F*Z ⌊F⌋₊|≤E)
    (separation : 2*G≤M*m^2/4*Δ^2) :
    ∃ j≤⌊H⌋₊,(∀ h≤⌊H⌋₊,Q j≤Q h) ∧
      |Q j-((a-k)+M*retainedMass s (γ*a) t F*Z ⌊F⌋₊)|≤R+D+E+M*s^2/2 := by
  obtain ⟨_,fc,zero,_⟩ := center
  have Hn := fc.1.trans fc.2
  have ah : ⌊F⌋₊≤⌊H⌋₊ := Nat.floor_mono fc.2
  have ar : |(⌊F⌋₊:ℝ)-F|≤1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le fc.1))]
    linarith only [Nat.lt_floor_add_one F]
  let C (h : ℕ) := retainedQueue (L*k) M s (γ*k) t h
  let Y (h : ℕ) := M*retainedMass s (γ*a) t h*Z h
  let A := M*retainedMass s (γ*a) t F*Z ⌊F⌋₊
  have compare (h : ℕ) (hh : h≤⌊H⌋₊) : |Q h-(C h+(a-k)+Y h)|≤R+D := by
    have ident := retained_budget_difference L M s γ t k a h
    have alg : Q h-(C h+(a-k)+Y h) =
        (Q h-(retainedQueue (L*a) M s (γ*a) t h+Y h))+
        ((a-k)*(L+γ*M*retainedMass s (γ*k) t h-1)+M*γ^2*(a-k)^2/2) := by
      dsimp only [C]; linarith only [ident]
    rw [alg]; exact (abs_add_le ..).trans (add_le_add (residual h hh) (shift h hh))
  have curv (h : ℕ) (hh : h≤⌊H⌋₊) := whole_horizon_retained_curvature Mn tn mn slope
    mass curve fc zero stationary h ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr hh).trans (Nat.floor_le Hn)⟩
  have cost : 0≤M*s^2/2 := by positivity
  have low : 0≤M*m^2/4 := by positivity
  obtain ⟨j,jin,best⟩ := (range (⌊H⌋₊+1)).exists_min_image Q ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩
  have jh := Nat.le_of_lt_succ (mem_range.mp jin)
  have leq (h) (hh : h≤⌊H⌋₊) := best h (mem_range.mpr (Nat.lt_succ_of_le hh))
  refine ⟨j,jh,leq,abs_le.mpr ⟨?_,?_⟩⟩
  · have bound := (abs_le.mp (compare j jh)).1
    have det := (curv j jh).1
    change _≤C j at det
    change _≤Q j-((a-k)+A)
    by_cases localRank : |(j:ℝ)-F|≤max Δ 1
    · have osc := (abs_le.mp (localOsc j jh localRank)).1
      change _≤Y j-A at osc
      linarith only [det,mul_nonneg low (sq_nonneg ((j:ℝ)-F)),bound,osc,cost]
    · have outside := (le_max_left Δ 1).trans (le_of_not_ge localRank)
      have ss := pow_le_pow_left₀ dn outside 2
      rw [sq_abs] at ss
      have gj := (abs_le.mp (global j jh)).1
      change _≤Y j at gj
      have ga : A≤G := (abs_le.mp anchor).2
      linarith only [mul_le_mul_of_nonneg_left ss low,det,separation,gj,ga,bound,en,cost]
  · have upper := (abs_le.mp (compare ⌊F⌋₊ ah)).2
    have osc := (abs_le.mp (localOsc ⌊F⌋₊ ah (ar.trans (le_max_right _ _)))).2
    change Y ⌊F⌋₊-A≤E at osc
    have det := (curv ⌊F⌋₊ ah).2
    change C ⌊F⌋₊≤_ at det
    have sq := pow_le_pow_left₀ (abs_nonneg _) ar 2
    rw [sq_abs,one_pow] at sq
    change Q j-((a-k)+A)≤_
    linarith only [leq ⌊F⌋₊ ah,upper,osc,det,mul_le_mul_of_nonneg_left sq cost]
end GTAll.Quenched
