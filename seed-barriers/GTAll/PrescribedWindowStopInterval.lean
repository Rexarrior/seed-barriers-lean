import GTAll.PrescribedWindowPhysicalMinimum
import GTAll.PrescribedWindowExtinctionDecomposition
import GTAll.PrescribedWindowFreeSecondMoment

namespace GTAll.ClockMargins
open MeasureTheory Set Finset Real GTAll.Clocks GTAll.ClockQueue GTAll.Pairing GTAll.Prescribed

local instance tileSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance tileSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- The physical free-end error at actual extinction is controlled by its
stopped maximum. This also covers equality with the deterministic horizon. -/
theorem free_at_actual_stop {n k : ℕ} [Nonempty (Fin (endCount k))] {j : Fin n → ℕ}
    (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) (z : ClockInput j) {r : ℝ} (hz : stopped idx z∈Icc 0 r) :
    |originalFreeDeviation idx z (stopped idx z)|≤freeEndMaximum j idx r z := by
  let w := originalTime idx z.2
  let p := activePrefix (fun v => (idx v).1) z.1.2 z.1.1 k ∅ (priorityList (Tuple.sort w))
  let M := (endCount k:ℝ)
  let F u := |traceFreeValue M w p u|
  change F (stopped idx z)≤sSup (F '' Icc 0 (min r (stopped idx z)))
  apply le_csSup ⟨2*M+2*p.length+1,?_⟩ (Set.mem_image_of_mem F (show stopped idx z∈Set.Icc 0 (min r (stopped idx z)) from ⟨hz.1,le_min hz.2 le_rfl⟩))
  rintro _ ⟨u,hu,rfl⟩
  exact trace_free_bound (Nat.cast_nonneg _) w p hu.1

/-- Probability of stopping inside a physical interval with a true drift
margin throughout. All three probability costs concern the same exact
initial budget, labels and clocks, and the free-end moment is stopped. -/
theorem stop_interval_price {n k : ℕ} [Nonempty (Fin (endCount k))] (j : Fin n → ℕ)
    (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) (ν : Measure ℕ) [IsProbabilityMeasure ν] (zero : ν.real {0}=0)
    (a : ℕ) (ha : a≤Fintype.card (Fin n)) (ap : 0<a) (jp : ∀ i,0<j i)
    {l r U d t e : ℝ} (np : 0<n) (dp : 0<d) (tp : 0<t) (early : 16*t≤1/2) (cap : ∀ i,(j i:ℝ)≤2*d)
    (thin : ν.real {1}*d≤1) (ln : 0≤l) (rn : 0≤r) (ru : r≤U) (clock : r≤clockTime (16*t)) (ep : 0<e) :
    let P := inputLaw j (fun _ => ν) a ha
    let σ := d*sqrt (n*t)
    (∀ u∈Icc l r,3*e*σ≤testDrift (k:=k) j (fun _ => ν) a u) →
    P.real {s | stopped idx s∈Icc l r}≤
      (2*exponentialSquarePrice*(16*exp (4*U))^2)*((endCount k:ℝ)*r+1)/(e*σ)^2+
      32768/e^2+(32768*(d⁻¹+32*d^2*t)/(e/2)^2+gaussianSeedMaximumMoment j ν a ha (clockTime (16*t))/(e/2*σ)^2) := by
  intro P σ margin
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have sp : 0<σ := mul_pos dp (sqrt_pos.mpr (mul_pos nr tp))
  let A := originalOrdinaryHeight j ν t d
  let F := {s | (e*σ)^2≤(freeEndMaximum j idx r s)^2}
  let W := {s | ∃ v∈Set.Icc (0:ℝ) 16,e≤|A v s|}
  let R s u := (meanProfile j (fun _ => ν) a u-observedInactive j s u)/σ-
    ordinaryField j s.1.1 ν u (fun i => (s.2 i,s.1.2 i))/σ
  let E := {s | ∃ u∈Icc 0 (clockTime (16*t)),e≤|R s u|}
  have incl : ∀ᵐ s ∂P,stopped idx s∈Icc l r → s∈(F∪W)∪E := by
    filter_upwards [sample_signs j idx (fun _ => ν) a ha ap jp] with s sig
    intro mem
    let τ := stopped idx s
    have um : τ∈Icc 0 r := ⟨ln.trans mem.1,mem.2⟩
    have good : τ∈Icc 0 (clockTime (16*t)) := ⟨um.1,um.2.trans clock⟩
    obtain ⟨v,vm,rv⟩ := (physical_clock_image tp early).symm ▸ good
    by_cases large : e*σ≤|originalFreeDeviation idx s τ|
    · exact Or.inl (Or.inl (pow_le_pow_left₀ (mul_pos ep sp).le (large.trans (free_at_actual_stop idx s um)) 2))
    by_cases high : e≤|A v s|
    · exact Or.inl (Or.inr ⟨v,vm,high⟩)
    apply Or.inr
    refine ⟨τ,good,?_⟩
    change e≤|R s τ|
    apply le_of_not_gt
    intro small
    have noise := (abs_lt.mp (lt_of_not_ge high)).1
    have free := (abs_lt.mp (lt_of_not_ge large)).1
    have loss := (abs_lt.mp small).1
    have id : sampleQueue idx s τ-testDrift (k:=k) j (fun _ => ν) a τ=
        originalFreeDeviation idx s τ+σ*(A v s+R s τ) := by
      change clockTime (v*t)=τ at rv
      dsimp only [A,originalOrdinaryHeight,R]; rw [rv]
      change _=originalFreeDeviation idx s τ+σ*(_/σ+(_/σ-_/σ))
      rw [show ∀ x y : ℝ,σ*(x/σ+(y/σ-x/σ))=y from fun x y => by field_simp [sp.ne']]
      dsimp only [sampleQueue,testDrift,originalFreeDeviation,observedInactive]; ring
    rw [sig.2.2] at id
    linarith only [id,free,mul_lt_mul_of_pos_left noise sp,mul_lt_mul_of_pos_left loss sp,margin τ mem]
  have fm := free_end_maximum_second_moment j idx (fun _ => ν) a ha rn ru
  have cost := mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=fun s => (freeEndMaximum j idx r s)^2)
    (.of_forall fun _ => sq_nonneg _) fm.1 ((e*σ)^2)
  have paid : P.real F≤(2*exponentialSquarePrice*(16*exp (4*U))^2)*((endCount k:ℝ)*r+1)/(e*σ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos (mul_pos ep sp))).mpr
    rw [mul_comm]
    exact cost.trans fm.2
  apply (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae incl)).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add ((measureReal_union_le F W).trans (add_le_add paid (joint_window_global j ν ha np dp tp early cap thin ep)))
  exact original_latent_error_probability j ν zero a ha np dp cap tp early ep

end GTAll.ClockMargins
