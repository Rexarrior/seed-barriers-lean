import GTAll.PrescribedWindowGaussianSeed
import GTAll.PhysicalSigns

namespace GTAll.Clocks
open MeasureTheory Set Finset GTAll.ClockMargins

local instance crossingSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance crossingSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- The seed-composition crossing event on all physical times has exactly
the original uniform-seed marginal. Its maximal probability is paid by the
actual maximum moment, even at empty and full budgets. -/
theorem physical_seed_crossing {n : ℕ} (j : Fin n → ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (a : ℕ) (ha : a≤Fintype.card (Fin n)) {r σ e : ℝ} (rn : 0≤r) (sp : 0<σ) (ep : 0<e) :
    let gap S u := inactiveProfile j (fun _ => ν) S u-meanProfile j (fun _ => ν) a u
    let A := {S | ∃ u∈Icc 0 r,e≤|gap S u/σ|}
    (inputLaw j (fun _ => ν) a ha).real {w | w.1.1∈A}=(seeds a ha).real A ∧
      (seeds a ha).real A≤gaussianSeedMaximumMoment j ν a ha r/(e*σ)^2 := by
  intro gap A
  let U := seeds a ha
  let R := Measure.pi (fun _ : Fin n => ν)
  let C := Measure.pi (fun i => Measure.pi (fun _ : Fin (j i) => lifetime))
  let M S := ⨆ t : Icc (0:ℝ) r,|gap S t.val|^2
  constructor
  · have seteq : {w : ClockInput j | w.1.1∈A}=(A ×ˢ Set.univ) ×ˢ Set.univ := by ext w; simp
    rw [seteq,inputLaw,measureReal_prod_prod,measureReal_prod_prod,measureReal_univ_eq_one,measureReal_univ_eq_one,mul_one,mul_one]
  · have bound (S : Finset (Fin n)) : BddAbove (Set.range (fun s : Icc (0:ℝ) r => |gap S s.val|^2)) := by
      let K := Finset.univ.image j
      let O k := Finset.univ.filter (fun i => j i=k)
      let c k := ((S∩O k).card:ℝ)-(a/(Fintype.card (Fin n):ℝ))*(O k).card
      refine ⟨(∑ k∈K,|c k| *(k:ℝ))^2,?_⟩
      rintro _ ⟨t,rfl⟩
      apply pow_le_pow_left₀ (abs_nonneg _)
      change |inactiveProfile _ _ _ _-meanProfile _ _ _ _|≤_
      rw [physical_seed_class_center,abs_neg]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro k _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have non : 0≤∫ w,inactiveEnds k t.val w ∂clockRowLaw k ν := integral_nonneg (fun w => (inactive_range _ _ w).1)
      rw [abs_of_nonneg non]
      exact (integral_mono (inactive_integrable _ _ _) (integrable_const (k:ℝ)) (fun w => (inactive_range _ _ w).2)).trans_eq (by simp)
    have non (S) : 0≤M S := (sq_nonneg _).trans (le_ciSup (bound S) (⟨0,le_rfl,rn⟩ : Icc (0:ℝ) r))
    let B := {S | (e*σ)^2≤M S}
    have pay := mul_meas_ge_le_integral_of_nonneg (μ:=U) (f:=M) (.of_forall non) Integrable.of_finite ((e*σ)^2)
    have sub : A⊆B := by
      rintro S ⟨u,hu,h⟩
      rw [abs_div,abs_of_pos sp,le_div_iff₀ sp] at h
      exact (pow_le_pow_left₀ (mul_pos ep sp).le h 2).trans (le_ciSup (bound S) (⟨u,hu⟩ : Icc (0:ℝ) r))
    apply (measureReal_mono (μ:=U) sub).trans
    apply (le_div_iff₀ (sq_pos_of_pos (mul_pos ep sp))).mpr
    change (e*σ)^2*U.real B≤gaussianSeedMaximumMoment j ν a ha r at pay
    simpa only [mul_comm] using pay

end GTAll.Clocks
