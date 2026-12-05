import GTAll.ConditionalProfileRates
import GTAll.DeadlineStationaryCurve

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Clocks GTAll.Path
open Classical
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
local instance queueNamedPowersSpace : MeasurableSpace (Finset V) := ⊤
local instance queueNamedPowersDiscrete : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

/-- Name the component power sums before comparison with the true graph
powers. The fourth power remains linear throughout seed averaging. -/
theorem profile_named_powers (k : ℕ) (hk : k≤Fintype.card V) (A : C → Finset V)
    (off : ∀ c d,c≠d → Disjoint (A c) (A d)) (H : ℕ) {d B P₂ P₃ P₄ : ℝ}
    (eq₂ : (∑ c,((A c).card:ℝ)^2)=P₂) (eq₃ : (∑ c,((A c).card:ℝ)^3)=P₃)
    (eq₄ : (∑ c,((A c).card:ℝ)^4)=P₄) :
    let n := (Fintype.card V:ℝ)
    0<n → 0<d → 0≤B → d/n≤1 → (k:ℝ)/n≤B/d^4 → (H:ℝ)≤B*n/d^4 → P₂≤B*n → P₃≤B*n*d^2 →
    (∫ s,running (profileError A (d/n) ((k:ℝ)/n) s) H ∂seeds k hk) ≤ B*Real.sqrt n/d+
      (B^3*n/d^6)/2+B^3*n/d^5+B^2/(2*d^2)+(B/d^3)^3*P₄/6 := by
  subst P₂
  subst P₃
  subst P₄
  exact profile_band_seed_average k hk A off H

omit [Fintype V] [DecidableEq V] in
/-- The physical retained error in terms of arbitrary named second and
third powers, independent of the instance used to enumerate graph components. -/
theorem profile_named_identity (A : C → Finset V) (S : Finset V) (p n P₂ P₃ : ℝ) (h : ℕ)
    (two : (∑ c,((A c).card:ℝ)^2)=P₂) (three : (∑ c,((A c).card:ℝ)^3)=P₃) :
    (h:ℝ)+componentMean A p S h-retainedMass (1+p*P₂) ((P₂/n)*S.card) (p^2*P₃) h=
      profileError A p ((S.card:ℝ)/n) S h := by
  subst P₂
  subst P₃
  unfold profileError retainedMass
  ring

end GTAll.Quenched
