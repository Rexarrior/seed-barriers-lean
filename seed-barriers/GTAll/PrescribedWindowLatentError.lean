import GTAll.PrescribedWindowJointOscillation
import GTAll.PrescribedWindowResidualTail
import GTAll.PrescribedWindowSeedCrossing

namespace GTAll.Clocks
open Filter MeasureTheory Finset Set GTAll.ClockMargins

local instance latentSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance latentSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

noncomputable def observedInactive {n : ℕ} (j : Fin n → ℕ) (z : ClockInput j) (u : ℝ) :=
  ∑ i,nonseedRow j z.1.1 u i (z.2 i,z.1.2 i)

/-- The whole original sample satisfies a uniform level bound on the difference
between its true centered latent height and its leading field. Use the
original uniform seeds in both the observed count and the deterministic mean. -/
theorem original_latent_error_probability {n : ℕ} (j : Fin n → ℕ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (zero : ν.real {0}=0) (a : ℕ) (ha : a≤Fintype.card (Fin n))
    {d t e : ℝ} (np : 0<n) (dp : 0<d) (cap : ∀ i,(j i:ℝ)≤2*d) (tp : 0<t)
    (early : 16*t≤1/2) (ep : 0<e) :
    let μ := inputLaw j (fun _ => ν) a ha
    let r := clockTime (16*t)
    let σ := d*Real.sqrt (n*t)
    μ.real {z | ∃ u∈Icc 0 r,e≤|(meanProfile j (fun _ => ν) a u-observedInactive j z u)/σ-
      ordinaryField j z.1.1 ν u (fun i => (z.2 i,z.1.2 i))/σ|}≤
      32768*(d⁻¹+32*d^2*t)/(e/2)^2+gaussianSeedMaximumMoment j ν a ha r/(e/2*σ)^2 := by
  intro μ r σ
  let P := Measure.pi (fun i => clockRowLaw (j i) ν)
  let U := seeds a ha
  letI : IsProbabilityMeasure U := by dsimp [U]; infer_instance
  let R S := {w | ∃ u∈Icc 0 r,e/2≤|residualField j S ν u w/σ|}
  let T := {S | ∃ u∈Icc 0 r,e/2≤|(inactiveProfile j (fun _ => ν) S u-meanProfile j (fun _ => ν) a u)/σ|}
  let J := {z : ClockInput j | (fun i => (z.2 i,z.1.2 i))∈R z.1.1}
  let B := {z : ClockInput j | z.1.1∈T}
  have np' : 0<(n:ℝ) := by exact_mod_cast np
  have sp : 0<σ := mul_pos dp (Real.sqrt_pos.mpr (mul_pos np' tp))
  have rn : 0≤r := (clock_inverse (mul_nonneg (by norm_num : (0:ℝ)≤16) tp.le) early (by norm_num)).1
  have C := original_seed_row_coordinates j ν a ha
  have split := C.quasiMeasurePreserving.tendsto_ae
    ((Measure.quasiMeasurePreserving_snd (μ:=U) (ν:=P)).tendsto_ae (physical_latent_height_decomposition j ν zero))
  have count := C.quasiMeasurePreserving.tendsto_ae
    ((Measure.quasiMeasurePreserving_fst (μ:=U) (ν:=P)).tendsto_ae (seeds_card_ae (V:=Fin n) a ha))
  have incl : {z : ClockInput j | ∃ u∈Icc 0 r,e≤|(meanProfile j (fun _ => ν) a u-observedInactive j z u)/σ-
      ordinaryField j z.1.1 ν u (fun i => (z.2 i,z.1.2 i))/σ|} ≤ᵐ[μ] (J∪B : Set (ClockInput j)) := by
    filter_upwards [split,count] with z decomp hc
    rintro ⟨u,hu,big⟩
    let S := z.1.1
    let w := fun i => (z.2 i,z.1.2 i)
    let m := meanProfile j (fun _ => ν) a u
    let g := inactiveProfile j (fun _ => ν) S u-m
    let A := ordinaryField j S ν u w
    let Z := residualField j S ν u w
    have h := decomp S u m
    change S.card=a at hc
    change m-observedInactive j z u=(m-meanProfile j (fun _ => ν) S.card u)+A+Z-(inactiveProfile j (fun _ => ν) S u-meanProfile j (fun _ => ν) S.card u) at h
    rw [hc] at h
    have id : (m-observedInactive j z u)/σ-A/σ=Z/σ-g/σ := by
      dsimp only [g,m] at *
      rw [h]; ring
    change e≤|(m-observedInactive j z u)/σ-A/σ| at big
    rw [id] at big
    by_cases hr : e/2≤|Z/σ|
    · exact Or.inl ⟨u,hu,hr⟩
    · apply Or.inr
      refine ⟨u,hu,?_⟩
      change e/2≤|g/σ|
      linarith only [big,abs_sub (Z/σ) (g/σ),lt_of_not_ge hr]
  have res : μ.real J≤32768*(d⁻¹+32*d^2*t)/(e/2)^2 :=
    original_seed_outer_bound j ν ha R (fun S => normalized_residual_crossing j S ν np dp cap tp early (half_pos ep))
  have seed := physical_seed_crossing j ν a ha rn sp (half_pos ep)
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae incl)).trans
    ((measureReal_union_le J B).trans (add_le_add res (seed.1.le.trans seed.2)))

end GTAll.Clocks
