import GTAll.QueueProfileOnLabels
import GTAll.QueueIntegratedPower
import GTAll.ConditionalProfileRates

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Marks GTAll.Clocks GTAll.Path
open Classical
attribute [local irreducible] ordinaryPower ordinaryBlock
local instance queueIntegratedProfileSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance queueIntegratedProfileDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Integrated mean-profile estimate on the actual environment law. The exact
uniform seed budget may depend on the entire revealed environment. The displayed
constants pay every term in eq:qc-profile, including the integrated S₄. -/
theorem original_profile_on_band (n N h : ℕ) (nz : 0<n) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (μ : Measure Bool) [IsProbabilityMeasure μ] {d a B : ℝ} (dp : 0<d) (ap : 0<a) (Bn : 0≤B)
    (edge : μ.real {true}=d/n) (p1 : d/n≤1) (ranks : (h:ℝ)≤B*n/d^4)
    (k : (Fin n → ℕ) × (Address N (Fin n) → Bool) → ℕ) (kn : ∀ z,k z≤n)
    (A : Set ((Fin n → ℕ) × (Address N (Fin n) → Bool)))
    (inside : ∀ z∈A,a/d≤1-(Fintype.card (Ordinary z.1):ℝ)*μ.real {true}) :
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address N (Fin n) => μ))
    let G (z : (Fin n → ℕ) × (Address N (Fin n) → Bool)) := (graph z.2).induce {v | z.1 v=1}
    let C (z) := ordinaryBlock z.1 (G z)
    let F (z) := ∫ S,running (profileError (C z) (d/n) ((k z:ℝ)/n) S) h
      ∂seeds (k z) (by simpa only [Fintype.card_fin] using kn z)
    (∀ z∈A,(k z:ℝ)/n≤B/d^4 ∧ ordinaryPower (G z) 2≤B*n ∧ ordinaryPower (G z) 3≤B*n*d^2) →
    (∫ z in A,F z ∂P)≤B*Real.sqrt n/d+(B^3*n/d^6)/2+B^3*n/d^5+B^2/(2*d^2)+32*B^3/a^5*(n/d^5) := by
  let Ω := (Fin n → ℕ) × (Address N (Fin n) → Bool)
  let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address N (Fin n) => μ))
  let G (z : Ω) := (graph z.2).induce {v | z.1 v=1}
  let X (z : Ω) := ordinaryPower (G z) 4
  let C (z : Ω) := ordinaryBlock z.1 (G z)
  let F (z : Ω) := ∫ S,running (profileError (C z) (d/n) ((k z:ℝ)/n) S) h
    ∂seeds (k z) (by simpa only [Fintype.card_fin] using kn z)
  let M := B*Real.sqrt n/d+(B^3*n/d^6)/2+B^3*n/d^5+B^2/(2*d^2)
  let α := (B/d^3)^3/6
  have αn : 0≤α := by dsimp [α]; positivity
  have Mn : 0≤M := by dsimp [M]; positivity
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  dsimp only
  intro band
  have each (z : Ω) (hz : z∈A) : F z≤M+α*X z := by
    have step := profile_on_ordinary_labels z.1 (G z) h (k z) (by simpa only [Fintype.card_fin] using kn z) d B
    simp only [Fintype.card_fin] at step
    have raw := step np dp Bn p1 (band z hz).1 ranks (band z hz).2.1 (band z hz).2.2
    change F z≤M+(B/d^3)^3*X z/6 at raw
    exact raw.trans_eq (by dsimp only [α]; ring)
  have iX : Integrable X P := by
    apply (integrable_const (μ:=P) ((n:ℝ)^4)).mono' (measurable_of_countable _).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro z
    have bound := ordinary_power_range (G z) 3
    have le : Fintype.card (Ordinary z.1)≤n := by simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i => z.1 i=1)
    rw [Real.norm_eq_abs,abs_of_nonneg bound.1]
    exact bound.2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le) _)
  have mA : MeasurableSet A := MeasurableSet.of_discrete
  have compare : (∫ z in A,F z ∂P)≤∫ z in A,M+α*X z ∂P := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun z => integral_nonneg (fun _ => running_nonneg _ _)))
      ((integrable_const M).add (iX.restrict.const_mul α))
    exact (ae_restrict_iff' mA).mpr (.of_forall each)
  have paid := integrated_ordinary_band_power n N 2 nz ν μ dp ap edge A inside
  change (∫ z in A,X z ∂P)≤_ at paid
  norm_num [Nat.factorial] at paid
  apply compare.trans
  rw [integral_add (integrable_const M) (iX.restrict.const_mul α),integral_const_mul,setIntegral_const,smul_eq_mul]
  apply (add_le_add (mul_le_of_le_one_left Mn measureReal_le_one) (mul_le_mul_of_nonneg_left paid αn)).trans_eq
  dsimp [M,α]
  field_simp
  ring

end GTAll.Quenched
