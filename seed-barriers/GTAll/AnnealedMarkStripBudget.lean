import GTAll.AnnealedMeanCurvature
import GTAll.AnnealedStripMaximum
import GTAll.ERBudget

namespace GTAll.ERCenter
open MeasureTheory Filter Finset GTAll.Rows GTAll.HitTimes GTAll.Marks

/-- Summing the true one-step mark envelope bounds the expected number of
changed rows on every deterministic early interval, even when q₂ varies. -/
theorem early_crossing_increment (c q L : ℝ) (cp : 0<c) (qp : 0<q) (large : 1+16*c/q<L) :
    ∀ᶠ d : ℝ in atTop,∀ n : ℕ,d^5≤n → ∀ g : ℕ → ℝ,ThresholdLaw c q d g →
    ∀ u v : ℕ,u+v≤cutoff L n d →
      n*(bin (d/n) (u+v) g-bin (d/n) u g)≤(1+4*L)*v := by
  filter_upwards [early_mark_derivatives c q L cp qp large] with d der
  intro n n5 g law u v h
  induction v with
  | zero => simp
  | succ v ih =>
    have prev := ih (by omega)
    have next := (der n n5 g law (u+v) (by omega)).1
    rw [Nat.cast_succ]
    calc
      (n:ℝ)*(bin (d/n) (u+(v+1)) g-bin (d/n) u g) =
          n*(bin (d/n) (u+v+1) g-bin (d/n) (u+v) g)+n*(bin (d/n) (u+v) g-bin (d/n) u g) := by
        rw [Nat.add_assoc]; ring
      _ ≤ (1+4*L)+(1+4*L)*v := add_le_add next prev
      _ = _ := by ring

theorem actual_early_strip_price (c q L : ℝ) (cp : 0<c) (qp : 0<q) (large : 1+16*c/q<L) :
    ∀ᶠ d : ℝ in atTop,∀ n : ℕ,d^5≤n →
    ∀ (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ],
      ν.real {0}=0 → ν.real {1}=(1-c/d)/d → q≤ν.real {2} → μ.real {true}=d/n →
    ∀ (S : Finset (Fin n)) (u v k : ℕ),u≤k → k≤u+v → u+v≤cutoff L n d →
    ∀ e : ℝ,0<e →
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)
    P.real {w | ∃ t : ℕ, u≤t ∧ t≤u+v ∧ e< |centeredCount S ν μ t w-centeredCount S ν μ k w|}
      ≤64*(1+4*L)*v/e^2 := by
  filter_upwards [early_crossing_increment c q L cp qp large] with d inc
  intro n n5 ν μ _ _ zero first two rate S u v k uk kv zone e ep
  have law := (threshold_law_of_atoms ν zero first two).1
  have qEq (t : ℕ) : erParameter ν μ t=bin (d/n) t (thresholdCDF ν) := by
    rw [←rate,←threshold_crossing_real]; exact congrArg ENNReal.toReal (threshold_binomial_parameter t ν μ).symm
  have delta := inc n n5 _ law u v zone
  rw [←qEq,←qEq] at delta
  have a := physical_strip_maximum (n:=n) S ν μ u v k uk kv ep
  let H := u+v
  let b := categoryLaw H ν μ
  have nested := rank_sets_mono H (Nat.le_add_right u v)
  have mass' := Finset.sum_le_sum_of_subset_of_nonneg nested
    (f:=fun j => b.real {j}) (fun _ _ _ => measureReal_nonneg)
  change mass _ (rankSet H u)≤mass _ (rankSet H H) at mass'
  rw [rank_parameter (Nat.le_add_right u v) ν μ,rank_parameter le_rfl ν μ] at mass'
  have diff : 0≤erParameter ν μ (u+v)-erParameter ν μ u := sub_nonneg.mpr mass'
  have card : (Fintype.card {i // i∉S}:ℝ)≤n := by
    exact_mod_cast (Fintype.card_le_of_injective _ (Subtype.val_injective (p:=fun i => i∉S))).trans_eq (Fintype.card_fin n)
  have small := (mul_le_mul_of_nonneg_right card diff).trans delta
  apply a.trans (div_le_div_of_nonneg_right _ (sq_nonneg _))
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ)≤64)

end GTAll.ERCenter
