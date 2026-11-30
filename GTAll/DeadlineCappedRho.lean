import GTAll.DeadlineStationaryCurve
import GTAll.DeadlineStationaryCap

namespace GTAll.Quenched

/-- Direct payment into the minimum of the two original caps, before rounding
the actual integer rank. The exact upper service uses a ceiling and costs one
unit of stationary slope. -/
theorem nominal_upper_mass_inside_cap {s b t F J Δ ℓ t₀ err : ℝ} (tp : 0≤t)
    (slope : 0≤s-t*F) (rank : 0≤F-(J-1)*Δ) (ℓp : 0<ℓ) (t₀p : 0≤t₀)
    (close : |retainedMass s b t F-t₀|≤(t₀/ℓ^2)/8)
    (gap : 8*(t₀/ℓ^2)≤(s-t*F)*((J-1)*Δ)) (rounding : (s-t*F)+err≤t₀/ℓ^2)
    (large : 1≤t₀/ℓ^2) :
    retainedMass s b t ⌈F-(J-1)*Δ⌉₊+err≤(⌊(1-4/ℓ^2)*min (retainedMass s b t F) t₀⌋₊:ℝ) := by
  have first := upper_checkpoint_mass (b:=b) tp slope rank
  have cap := deadline_cap_rounding t₀p ℓp close
  dsimp only at first cap
  linarith only [first,cap,gap,rounding,large]

/-- On the whole preminimum interval, the retained mass is nonnegative
and nondecreasing when the derivative at the right endpoint is nonnegative. -/
theorem retained_mass_between {s b t F u : ℝ} (tp : 0≤t) (bp : 0≤b) (slope : 0≤s-t*F)
    (uf : u≤F) {h : ℝ} (h₀ : 0≤h) (hu : h≤u) :
    0≤retainedMass s b t h ∧ retainedMass s b t h≤retainedMass s b t u := by
  have mono {x y : ℝ} (xy : x≤y) (yf : y≤F) : retainedMass s b t x≤retainedMass s b t y := by
    have gap := sub_nonneg.mpr xy
    have mid : s-t*(x+y)/2≥0 := by
      have diff := mul_nonneg tp (show 0≤2*F-(x+y) by linarith)
      linarith only [diff,slope]
    have cost := mul_nonneg gap mid
    dsimp [retainedMass]
    nlinarith only [cost]
  exact ⟨bp.trans (by simpa [retainedMass] using mono h₀ (hu.trans uf)),mono hu uf⟩

end GTAll.Quenched
