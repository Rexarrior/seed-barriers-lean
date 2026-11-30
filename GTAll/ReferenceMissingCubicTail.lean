import GTAll.ReferenceMissingCubic

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Clocks GTAll.Marks
open Classical
set_option maxHeartbeats 1400000
local instance removedSeedSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance removedSeedDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Markov on the true adaptive finite seed law, followed by integration on
the graph band. The threshold ε n d² is the scale of the reference cubic mass. -/
theorem original_missing_cubic_tail {n N : ℕ} (nz : 0<n) {a d K : ℝ} (ap : 0<a) (dp : 0<d) (kp : 0≤K)
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (rate : μ.real {true}=d/n)
    (A : Set ((Fin n → ℕ) × (Address N (Fin n) → Bool)))
    (inside : ∀ z∈A,a/d≤1-(Fintype.card (Ordinary z.1):ℝ)*μ.real {true})
    (k : ∀ r : Fin n → ℕ, SimpleGraph (Ordinary r) → ℕ) (kn : ∀ r H,k r H≤n)
    (budget : ∀ z∈A,(k z.1 ((graph z.2).induce {v | z.1 v=1}):ℝ)≤K*n/d^4) {ε : ℝ} (ep : 0<ε) :
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address N (Fin n) => μ))
    let H (z : (Fin n → ℕ) × (Address N (Fin n) → Bool)) := (graph z.2).induce {v | z.1 v=1}
    let θ (z : (Fin n → ℕ) × (Address N (Fin n) → Bool)) := seeds (V:=Fin n) (k z.1 (H z)) (by simpa only [Fintype.card_fin] using kn z.1 (H z))
    let T (z : (Fin n → ℕ) × (Address N (Fin n) → Bool)) (S : Finset (Fin n)) := ∑ c : (H z).ConnectedComponent,
      if S∈seedHit (ordinaryBlock z.1 (H z) c) then ((ordinaryBlock z.1 (H z) c).card:ℝ)^3 else 0
    (∫ z in A,(θ z).real {S | ε*n*d^2≤T z S} ∂P)≤192*K/(a^5*ε*d^2) := by
  intro P H θ T
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  let b := ε*n*d^2
  have bp : 0<b := by dsimp only [b]; positivity
  let E z := {S | b≤T z S}
  let m z := ∫ S,T z S ∂θ z
  have non (z S) : 0≤T z S := sum_nonneg (fun _ _ => by split_ifs <;> positivity)
  have pt (z) : (θ z).real (E z)*b≤m z := by
    have eq := integral_mono (μ:=θ z) ((integrable_const b).indicator (E z).to_countable.measurableSet)
      (Integrable.of_finite (f:=T z)) (fun S => show (E z).indicator (fun _ => b) S≤T z S from by
        by_cases h : S∈E z
        · rw [Set.indicator_of_mem h]; exact h
        · rw [Set.indicator_of_not_mem h]; exact non z S)
    simpa only [integral_indicator (E z).to_countable.measurableSet,setIntegral_const,smul_eq_mul] using eq
  have crude (z S) : T z S≤(n:ℝ)^3 := by
    apply (sum_le_sum (fun c _ => show (if _ then _ else _)≤((ordinaryBlock z.1 (H z) c).card:ℝ)^3 by split_ifs; exact le_rfl; positivity)).trans
    rw [ordinary_power_any_enumeration z.1 (H z) _ 3]
    have sz := ordinary_power_range (H z) 2
    have v : Fintype.card (Ordinary z.1)≤n := by simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun v => z.1 v=1)
    exact sz.2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast v) _)
  have im : Integrable m P := (integrable_const ((n:ℝ)^3)).mono' (measurable_of_countable _).aestronglyMeasurable
    (.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (non z))]
      exact (integral_mono (μ:=θ z) Integrable.of_finite (integrable_const _) (crude z)).trans_eq (by simp))
  have ie : Integrable (fun z => (θ z).real (E z)) P := (integrable_const (1:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have sum := integral_mono (μ:=P.restrict A) ((ie.integrableOn (s:=A)).mul_const b) (im.integrableOn (s:=A)) pt
  change (∫ z in A,(θ z).real (E z)*b ∂P)≤_ at sum
  rw [integral_mul_const] at sum
  have pay := sum.trans (original_missing_cubic_mean nz ap dp kp ν μ rate A inside k kn budget)
  apply ((le_div_iff₀ bp).mpr pay).trans_eq
  dsimp [b]; field_simp; ring

end GTAll.Quenched
