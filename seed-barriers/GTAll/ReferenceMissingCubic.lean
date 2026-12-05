import GTAll.QueueIntegratedPower
import GTAll.QueueInstancePowers
import GTAll.ReferenceSeededPower

namespace GTAll.Quenched
open MeasureTheory Finset GTAll.Clocks GTAll.Marks
open Classical
local instance missingCubicSeedSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance missingCubicSeedDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

set_option maxHeartbeats 1500000 in
/-- The actual fourth component moment pays the mean cubic mass removed
by the environment-dependent uniform seed set. The displayed constant
does not depend on the numerical budget, edge mask, or threshold tail. -/
theorem original_missing_cubic_mean {n N : ℕ} (nz : 0<n) {a d K : ℝ} (ap : 0<a) (dp : 0<d) (kp : 0≤K)
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (rate : μ.real {true}=d/n)
    (A : Set ((Fin n → ℕ) × (Address N (Fin n) → Bool)))
    (inside : ∀ z∈A,a/d≤1-(Fintype.card (Ordinary z.1):ℝ)*μ.real {true})
    (k : ∀ r : Fin n → ℕ, SimpleGraph (Ordinary r) → ℕ) (kn : ∀ r H,k r H≤n)
    (budget : ∀ z∈A,(k z.1 ((graph z.2).induce {v | z.1 v=1}):ℝ)≤K*n/d^4) :
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address N (Fin n) => μ))
    let lost (z : (Fin n → ℕ) × (Address N (Fin n) → Bool)) :=
      let H := (graph z.2).induce {v | z.1 v=1}
      let θ := seeds (V:=Fin n) (k z.1 H) (by simpa only [Fintype.card_fin] using kn z.1 H)
      ∫ S,∑ c : H.ConnectedComponent,if S∈seedHit (ordinaryBlock z.1 H c) then
        ((ordinaryBlock z.1 H c).card:ℝ)^3 else 0 ∂θ
    (∫ z in A,lost z ∂P)≤(192*K/a^5)*n := by
  intro P lost
  let F (z : (Fin n → ℕ) × (Address N (Fin n) → Bool)) := ordinaryPower ((graph z.2).induce {v | z.1 v=1}) 4
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have fourth := integrated_ordinary_band_power n N 2 nz ν μ dp ap rate A inside
  have Fbd (z) : F z∈Set.Icc 0 ((n:ℝ)^4) := by
    let H := (graph z.2).induce {v | z.1 v=1}
    have h := ordinary_power_range H 3
    have le : Fintype.card (Ordinary z.1)≤n := by simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun v => z.1 v=1)
    exact ⟨h.1,h.2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le) _)⟩
  have fp := div_nonneg kp (pow_nonneg dp.le 4)
  have int : Integrable F P := (integrable_const ((n:ℝ)^4)).mono' (measurable_of_countable _).aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (Fbd z).1]; exact (Fbd z).2)
  have pt (z) (hz : z∈A) : lost z≤K/d^4*F z := by
    let H := (graph z.2).induce {v | z.1 v=1}
    have le := expected_seeded_power (k z.1 H) (by simpa only [Fintype.card_fin] using kn z.1 H) (ordinaryBlock z.1 H) 3
    change lost z≤(k z.1 H:ℝ)/(Fintype.card (Fin n):ℝ)*(∑ c : H.ConnectedComponent,((ordinaryBlock z.1 H c).card:ℝ)^4) at le
    have sumId : (∑ c : H.ConnectedComponent,((ordinaryBlock z.1 H c).card:ℝ)^4)=F z := by
      apply Eq.trans _ (ordinary_blocks_power z.1 H 4)
      apply sum_congr _ (fun _ _ => rfl)
      exact congrArg (fun j : Fintype H.ConnectedComponent => @Finset.univ _ j) (Subsingleton.elim _ _)
    rw [sumId] at le
    have hcard : (Fintype.card (Fin n):ℝ)=(n:ℝ) := by simp
    rw [hcard] at le
    apply le.trans
    apply mul_le_mul_of_nonneg_right _ (Fbd z).1
    apply (div_le_iff₀ np).mpr
    exact (budget z hz).trans_eq (by ring)
  have non (z) : 0≤lost z := integral_nonneg (fun S => sum_nonneg (fun c _ => by split_ifs <;> positivity))
  have aept : ∀ᵐ z ∂P.restrict A,lost z≤K/d^4*F z := (ae_restrict_mem A.to_countable.measurableSet).mono pt
  have int' := (int.integrableOn (s:=A)).const_mul (K/d^4)
  have il : IntegrableOn lost A P := int'.mono' (measurable_of_countable _).aestronglyMeasurable
    (aept.mono fun z h => by rw [Real.norm_eq_abs,abs_of_nonneg (non z)]; exact h)
  have pay := integral_mono_ae il int' aept
  rw [integral_const_mul] at pay
  apply pay.trans ((mul_le_mul_of_nonneg_left fourth fp).trans_eq ?_)
  norm_num [Nat.factorial]
  field_simp
  ring

end GTAll.Quenched
