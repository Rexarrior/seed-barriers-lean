import GTAll.QueueIntegratedProfile

namespace GTAll.Quenched
open MeasureTheory Finset GTAll.Clocks GTAll.Marks GTAll.Path
open Classical
local instance queueProfileIntegrableSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance queueProfileIntegrableDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Bochner integrability of the exact seed-profile on the true environment
band, including threshold laws of unbounded support. A deterministic finite
vertex bound gives domination for each n. -/
theorem integrable_physical_profile_on_band (n N h : ℕ) (nz : 0<n)
    (P : Measure ((Fin n → ℕ) × (Address N (Fin n) → Bool))) [IsFiniteMeasure P]
    (k : (Fin n → ℕ) × (Address N (Fin n) → Bool) → ℕ) (kn : ∀ z,k z≤n)
    (A : Set ((Fin n → ℕ) × (Address N (Fin n) → Bool))) {d B : ℝ} (dp : 0<d) (Bn : 0≤B)
    (p1 : d/n≤1) (ranks : (h:ℝ)≤B*n/d^4) :
    let G (z : (Fin n → ℕ) × (Address N (Fin n) → Bool)) := (graph z.2).induce {v | z.1 v=1}
    let F z := ∫ S,running (profileError (ordinaryBlock z.1 (G z)) (d/n) ((k z:ℝ)/n) S) h
      ∂seeds (k z) (by simpa only [Fintype.card_fin] using kn z)
    (∀ z∈A,(k z:ℝ)/n≤B/d^4 ∧ ordinaryPower (G z) 2≤B*n ∧ ordinaryPower (G z) 3≤B*n*d^2) →
    IntegrableOn F A P := by
  let Ω := (Fin n → ℕ) × (Address N (Fin n) → Bool)
  let G (z : Ω) := (graph z.2).induce {v | z.1 v=1}
  let F (z : Ω) := ∫ S,running (profileError (ordinaryBlock z.1 (G z)) (d/n) ((k z:ℝ)/n) S) h
    ∂seeds (k z) (by simpa only [Fintype.card_fin] using kn z)
  let M := B*Real.sqrt n/d+(B^3*n/d^6)/2+B^3*n/d^5+B^2/(2*d^2)
  let α := (B/d^3)^3/6
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  dsimp only
  intro band
  apply (integrable_const (μ:=P.restrict A) (M+α*(n:ℝ)^4)).mono' (measurable_of_countable F).aestronglyMeasurable
  apply (ae_restrict_iff' MeasurableSet.of_discrete).mpr (Filter.Eventually.of_forall ?_)
  intro z hz
  obtain ⟨b,two,three⟩ := band z hz
  have bound := profile_on_ordinary_labels z.1 (G z) h (k z) (by simpa only [Fintype.card_fin] using kn z) d B
  simp only [Fintype.card_fin] at bound
  have estimate := bound np dp Bn p1 b ranks two three
  have ceiling := (ordinary_power_range (G z) 3).2
  have size : Fintype.card (Ordinary z.1)≤n := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i => z.1 i=1)
  have sc : (Fintype.card (Ordinary z.1):ℝ)≤(n:ℝ) := by exact_mod_cast size
  have fourth := ceiling.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) sc 4)
  have nf : 0≤F z := integral_nonneg (fun _ => running_nonneg _ _)
  rw [Real.norm_eq_abs,abs_of_nonneg nf]
  change F z≤M+α*(n:ℝ)^4
  change F z≤M+(B/d^3)^3*ordinaryPower (G z) 4/6 at estimate
  have up := mul_le_mul_of_nonneg_left fourth (show 0≤α by dsimp [α]; positivity)
  dsimp only [α] at up ⊢
  linarith only [estimate,up]

end GTAll.Quenched
