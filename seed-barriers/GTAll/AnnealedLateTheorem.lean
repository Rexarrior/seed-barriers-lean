import GTAll.AnnealedLateModel
import GTAll.AnnealedFloorBand
import GTAll.ERThresholdLaw

namespace GTAll.ERCenter
open GTAll.Rows Finset MeasureTheory Filter Topology GTAll.Marks GTAll.HitTimes GTAll.ERFixedMargin

/-- The full manuscript estimate eq:qc-late on the originally sampled
labelled graph (including its latent post-stop ranks). The starting rank is
the literal floored cutoff. The exponent and large-degree threshold are
common to every positive threshold law and every seed set. -/
theorem uniform_original_late_band (c q₀ L₀ κ : ℝ) (cp : 0<c) (qp : 0<q₀) (κp : 0<κ)
    (kq : κ<q₀) (large : 1+16*c/q₀<L₀/2) :
    ∃ b>0,∀ᶠ d : ℝ in atTop,∀ (n : ℕ),d^5≤n →
    ∀ (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ],
    ν.real {0}=0 → ν.real {1}=(1-c/d)/d → q₀≤ν.real {2} → μ.real {true}=d/n →
    ∀ S : Finset (Fin n),
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)
    P.real {w | ∃ t : ℕ,⌊L₀*n/d^3⌋₊≤t ∧ t≤⌊κ*n⌋₊ ∧
      (S.card:ℝ)+lastingCount S w.1 (fullTape S w.1 w.2) t-t≤0}≤2*((n:ℝ)+1)*Real.exp (-(b*n/d^5)) := by
  obtain ⟨ε,f,_,fp,zones⟩ := medium_late_margins c q₀ (L₀/2) κ cp qp kq large
  let a := q₀/16
  let b := min (a^2/(4+2*a/3)) (f^2/(2*(1+f/3)))
  have ap : 0<a := div_pos qp (by norm_num)
  have bp : 0<b := lt_min (by positivity) (by positivity)
  have L1 : 1≤L₀/2 := by linarith only [large,div_pos (mul_pos (by norm_num : (0:ℝ)<16) cp) qp]
  refine ⟨b,bp,?_⟩
  filter_upwards [zones,eventually_ge_atTop (1:ℝ)] with d zone d1
  intro n n5 ν μ _ _ zero first two rate S
  have dp := zero_lt_one.trans_le d1
  have np := (pow_pos dp 5).trans_le n5
  let g := thresholdCDF ν
  have law := (threshold_law_of_atoms ν zero first two).1
  have mono : Monotone g := fun _ _ le => measureReal_mono (Set.Iic_subset_Iic.mpr le)
  have Z := zone n n5 g law mono
  let K := Icc ⌊L₀*n/d^3⌋₊ ⌊κ*n⌋₊
  have qEq (t : ℕ) : erParameter ν μ t=bin (d/n) t g := by
    rw [←rate,←threshold_crossing_real]
    exact congrArg ENNReal.toReal (threshold_binomial_parameter t ν μ).symm
  have first' : g 1≤1/d := by
    rw [show g 1=(1-c/d)/d from law.first]
    exact div_le_div_of_nonneg_right (sub_le_self _ (div_nonneg cp.le dp.le)) dp.le
  have test (t : ℕ) (ht : t∈K) := mem_Icc.mp ht
  have price (t : ℕ) (ht : t∈K) :
      ((Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)).real
        {w | (S.card:ℝ)+lastingCount S w.1 (fullTape S w.1 w.2) t-t≤0}≤2*Real.exp (-(b*n/d^5)) := by
    have lo : ⌊(2*(L₀/2))*n/d^3⌋₊≤t := by rw [show 2*(L₀/2)=L₀ by ring]; exact (test t ht).1
    have interval := late_floor_band d1 n5 L1 t lo
    have ru : (t:ℝ)/n≤κ := (div_le_iff₀ np).mpr ((show (t:ℝ)≤(⌊κ*n⌋₊:ℕ) by exact_mod_cast (test t ht).2).trans
      (Nat.floor_le (mul_nonneg κp.le np.le)))
    exact physical_late_rank_price S t ν μ np d1 ap fp rate law.zero first' interval.2
      (fun h => (Z.1 t interval.1 h).trans_eq (by rw [qEq]))
      (fun h => (Z.2 t h ru).trans_eq (by rw [qEq])) (q:=b) le_rfl
  have bound := nonpositive_rank_union S ν μ K price
  have top : ⌊κ*n⌋₊≤n := by
    have κ1 : κ≤1 := kq.le.trans (two.trans measureReal_le_one)
    exact Nat.floor_le_of_le (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right κ1 np.le))
  have ks : K⊆range (n+1) := fun t ht => mem_range.mpr (Nat.lt_succ_of_le ((test t ht).2.trans top))
  have count : (K.card:ℝ)≤n+1 := by exact_mod_cast (card_le_card ks).trans_eq (card_range (n+1))
  dsimp only
  have eq : {w : (Fin n → ℕ) × Innovations n (Fin n) | ∃ t : ℕ,⌊L₀*n/d^3⌋₊≤t ∧ t≤⌊κ*n⌋₊ ∧
    (S.card:ℝ)+lastingCount S w.1 (fullTape S w.1 w.2) t-t≤0} =
    {w | ∃ t∈K,(S.card:ℝ)+lastingCount S w.1 (fullTape S w.1 w.2) t-t≤0} := by
    ext w; simp only [Set.mem_setOf_eq,K,mem_Icc,and_assoc]
  rw [eq]
  exact bound.trans ((mul_le_mul_of_nonneg_right count (by positivity)).trans_eq (by ring))

end GTAll.ERCenter
