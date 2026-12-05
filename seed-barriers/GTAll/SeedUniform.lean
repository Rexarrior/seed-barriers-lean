import GTAll.SeedMixtureBound

namespace GTAll.Clocks

open Finset MeasureTheory
variable {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℕ) (ν : I → Measure ℕ)
variable [∀ i,IsProbabilityMeasure (ν i)]

theorem mean_profile_lipschitz {u v D : ℝ} (hu : 0≤u) (hv : u≤v) (degree : ∀ i,(d i:ℝ)≤D)
    {a : ℕ} (ha : a≤Fintype.card I) :
    meanProfile d ν a u-meanProfile d ν a v∈Set.Icc 0 (Fintype.card I*D^2*(v-u)) := by
  have base := profile_lipschitz d ν ∅ hu hv degree
  simp only [complement_profile,sum_empty,sub_zero] at base
  have lo : 0≤1-a/(Fintype.card I:ℝ) := by
    by_cases zero : Fintype.card I=0
    · simp [zero]
    · have hp : (0:ℝ)<Fintype.card I := by exact_mod_cast Nat.pos_of_ne_zero zero
      apply sub_nonneg.mpr ((div_le_one hp).mpr (by exact_mod_cast ha))
  have hi : 1-a/(Fintype.card I:ℝ)≤1 := sub_le_self _ (by positivity)
  unfold meanProfile; rw [←mul_sub]
  exact ⟨mul_nonneg lo base.1,(mul_le_mul_of_nonneg_right hi base.1).trans (by simpa using base.2)⟩

theorem seed_profile_grid [MeasurableSpace (Finset I)] [DiscreteMeasurableSpace (Finset I)]
    {N : ℕ} (g : Fin N → ℝ) {D e : ℝ} (hD : 0<D) (he : 0<e) (degree : ∀ i,(d i:ℝ)≤D)
    {a : ℕ} (ap : 0<a) (ha : a≤Fintype.card I) :
    (seeds a ha).real (⋃ k,{S | e≤|inactiveProfile d ν S (g k)-meanProfile d ν a (g k)|})≤
    2*N*(if a=Fintype.card I then 0 else Real.exp (-(e^2)/(2*a*D^2))) := by
  apply (measureReal_iUnion_fintype_le _).trans
  by_cases full : a=Fintype.card I
  · subst a; simp [all_seed_error_zero d ν _ he]
  · have bound (k : Fin N) := seed_profile_tail d ν hD he degree (g k) ap ha
    apply (sum_le_sum (s:=univ) (fun k _ => bound k)).trans_eq
    simp [full]; ring

end GTAll.Clocks
