import GTAll.QueueSeedAbsoluteMoment
import GTAll.DeadlineMaskRates

namespace GTAll.Service
open MeasureTheory Finset Filter Topology Real GTAll.Quenched GTAll.Clocks
open Classical
local instance passingSeedSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance passingSeedDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Conditional on *every* admissible frozen population and budget, the
outside-seed-count clause of the mask fails with vanishing probability.
The estimate is for the exact uniform seed sample, including its finite
population correction through the complementary ordinary count. -/
theorem original_refined_seed_count {d : ℕ → ℝ} {B C C_m : ℝ} (bp : 0<B) (cn : 0≤C) (mp : 0<C_m)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∀ ε>0,∀ᶠ n : ℕ in atTop,∀ (k : ℕ) (kn : k≤n) (L : Finset (Fin n)),
      (k:ℝ)≤C*n/(d n)^4 → (Lᶜ.card:ℝ)≤n/d n →
      (seeds k (by simpa only [Fintype.card_fin] using kn)).real
        {S : Finset (Fin n) | B*n/(d n)^4/(log n)^5/C_m≤|((L∩S).card:ℝ)-k*(L.card:ℝ)/n|}<ε := by
  intro ε ep
  have small := ((deadline_mask_small_terms 10 pos lower upper).2 3 (by decide)).const_mul (C*(C_m/B)^2)
  rw [mul_zero] at small
  have logg := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [pos,eventually_gt_atTop (0:ℕ),logg.eventually_gt_atTop 0,small.eventually (gt_mem_nhds (sq_pos_of_pos ep))]
    with n dp nz lp tiny
  intro k kn L cap ord
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  let τ := B*n/(d n)^4/(log n)^5/C_m
  let P := seeds (V:=Fin n) k (by simpa only [Fintype.card_fin] using kn)
  let X (S : Finset (Fin n)) := |((L∩S).card:ℝ)-k*(L.card:ℝ)/n|
  have tp : 0<τ := by dsimp only [τ]; positivity
  have bound : (∫ S,X S ∂P)≤sqrt ((k/(n:ℝ))*Lᶜ.card) := by
    simpa only [X,P,Fintype.card_fin] using outside_seed_absolute_moment k (by simpa only [Fintype.card_fin] using kn) L
  have v : (k/(n:ℝ))*Lᶜ.card≤C*n/(d n)^5 := by
    have p := mul_le_mul (div_le_div_of_nonneg_right cap np.le) ord (Nat.cast_nonneg _)
      (by positivity)
    exact p.trans_eq (by field_simp; ring)
  have paid := (mul_meas_ge_le_integral_of_nonneg (μ:=P) (.of_forall (fun s => (abs_nonneg _ : 0≤X s))) Integrable.of_finite τ)
  have price : P.real {S | τ≤X S}≤sqrt (C*n/(d n)^5)/τ := by
    apply (le_div_iff₀ tp).mpr
    simpa only [mul_comm τ] using paid.trans (bound.trans (sqrt_le_sqrt v))
  apply price.trans_lt
  apply (sq_lt_sq₀ (by positivity) ep.le).mp
  rw [div_pow,sq_sqrt (by positivity : 0≤C*n/(d n)^5)]
  refine Eq.trans_lt ?_ tiny
  dsimp only [τ]; field_simp; ring
end GTAll.Service
