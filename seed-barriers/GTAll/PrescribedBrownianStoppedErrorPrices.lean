import GTAll.PrescribedWindowStopInterval
import GTAll.PrescribedWindowResidualSupremum
namespace GTAll.Clocks
open MeasureTheory Finset Set Filter Topology GTAll.Path GTAll.ClockMargins GTAll.ClockQueue GTAll.Pairing
local instance brownErrorSeedMeas (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance brownErrorSeedDisc (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

private theorem brownian_residual_mean_bounds (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] (u : ℝ) :
    residualMean j ν u∈Icc 0 (j:ℝ) := by
  let h (w : (Fin j → ℝ) × ℕ) := residual_range j w.2 _ (count_le_degree u w.1)
  refine ⟨integral_nonneg (fun w => (h w).1),?_⟩
  apply (integral_mono (physical_residual_integrable j ν u) (integrable_const (j:ℝ)) (fun w => (h w).2)).trans
  simp


/-- A finite price for the supremum of the residual over the entire
original clock interval with arbitrary normalization and fixed seed set. -/
theorem closed_residual_crossing_price {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n)) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {d r e σ : ℝ} (dp : 0<d) (cap : ∀ i,(j i:ℝ)≤2*d) (rn : 0≤r)
    (ep : 0<e) (sp : 0<σ) :
    let P := Measure.pi (fun i => clockRowLaw (j i) ν)
    P.real {w | ∃ u∈Icc 0 r,e≤|residualField j S ν u w/σ|}≤1024*n*(d+d^4*r)*r/(e*σ)^2 := by
  intro P
  let X (i : Fin n) (ω : ∀ v,(Fin (j v) → ℝ) × ℕ) (s : Time 0 r) := if i∈S then 0 else
    residualLoss (j i) s.val (ω i)-residualLoss (j i) 0 (ω i)
  let M w := ⨆ s : Time 0 r,|residualField j S ν s.val w|
  have orig := residual_clock_loss_supremum j S ν cap dp.le (le_refl 0) rn
  have replace : (fun w => (⨆ s : Time 0 r,|centered X P w s|)^2)=ᵐ[P] fun w => (M w)^2 := by
    filter_upwards [centered_fields_zero j ν] with w good
    congr 1
    apply congrArg iSup
    funext s
    have h := residual_field_increment j S ν s w
    change centered X P w s=residualField j S ν s.val w-residualField j S ν 0 w at h
    rw [h,(good S).2,sub_zero]
  have integr : Integrable (fun w => (M w)^2) P := orig.2.1.congr replace

  let B := {w | (e*σ)^2≤(M w)^2}
  have paid := mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=fun w => (M w)^2) (.of_forall fun w => sq_nonneg _) integr ((e*σ)^2)
  change (e*σ)^2*P.real B≤_ at paid
  have bound (w : ∀ i,(Fin (j i) → ℝ) × ℕ) : BddAbove (Set.range (fun s : Time 0 r => |residualField j S ν s.val w|)) := by
    refine ⟨∑ i,(j i:ℝ),?_⟩
    rintro _ ⟨s,rfl⟩
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    by_cases hi : i∈S
    · simp [hi]
    · simp only [hi,if_false]
      have low := residual_range (j i) (w i).2 _ (count_le_degree s.val (w i).1)
      change residualLoss (j i) s.val (w i)∈Icc 0 (j i:ℝ) at low
      have av := brownian_residual_mean_bounds (j i) ν s.val
      exact abs_le.mpr ⟨by linarith only [low.1,av.2],by linarith only [low.2,av.1]⟩
  have incl : {w | ∃ u∈Icc 0 r,e≤|residualField j S ν u w/σ|}⊆B := by
    rintro w ⟨u,mem,large⟩
    rw [abs_div,abs_of_pos sp,le_div_iff₀ sp] at large
    exact pow_le_pow_left₀ (mul_pos ep sp).le (large.trans (le_ciSup (bound w) (⟨u,mem⟩ : Time 0 r))) 2
  apply (measureReal_mono (μ:=P) incl).trans
  apply (le_div_iff₀ (sq_pos_of_pos (mul_pos ep sp))).mpr
  rw [mul_comm]
  apply paid.trans
  rw [←integral_congr_ae replace]
  simpa only [sub_zero] using orig.2.2

/-- The actual free-end deviation is tested only while the process
is alive, including its extinction time and the deterministic endpoint. -/
theorem closed_stopped_free_price {n k : ℕ} [Nonempty (Fin (endCount k))]
    (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) (ν : Fin n → Measure ℕ)
    [∀ i,IsProbabilityMeasure (ν i)] (a : ℕ) (ha : a≤Fintype.card (Fin n))
    {r U e σ : ℝ} (rn : 0≤r) (ru : r≤U) (ep : 0<e) (sp : 0<σ) :
    let P := inputLaw j ν a ha
    P.real {z | ∃ u∈Icc 0 r,u≤stopped idx z ∧ e≤|originalFreeDeviation idx z u/σ|}≤
      (2*exponentialSquarePrice*(16*Real.exp (4*U))^2)*((endCount k:ℝ)*r+1)/(e*σ)^2 := by
  intro P
  let E := {z | (e*σ)^2≤(freeEndMaximum j idx r z)^2}
  have cover : {z | ∃ u∈Icc 0 r,u≤stopped idx z ∧ e≤|originalFreeDeviation idx z u/σ|} ⊆ E := by
    rintro z ⟨u,hu,alive,large⟩
    let w := originalTime idx z.2
    let p := activePrefix (fun v => (idx v).1) z.1.2 z.1.1 k ∅ (priorityList (Tuple.sort w))
    let M := (endCount k:ℝ)
    let F t := |traceFreeValue M w p t|
    have cap : |originalFreeDeviation idx z u|≤freeEndMaximum j idx r z := by
      change F u≤sSup (F '' Icc 0 (min r (stopped idx z)))
      have mem : u∈Icc 0 (min r (stopped idx z)) := ⟨hu.1,le_min hu.2 alive⟩
      apply le_csSup ⟨2*M+2*p.length+1,?_⟩ (Set.mem_image_of_mem F mem)
      rintro _ ⟨t,ht,rfl⟩
      exact trace_free_bound (Nat.cast_nonneg _) w p ht.1
    rw [abs_div,abs_of_pos sp,le_div_iff₀ sp] at large
    exact pow_le_pow_left₀ (mul_pos ep sp).le (large.trans cap) 2
  apply (measureReal_mono (μ:=P) cover).trans
  have m := free_end_maximum_second_moment j idx ν a ha rn ru
  have paid := mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=fun z => (freeEndMaximum j idx r z)^2)
    (.of_forall (fun _ => sq_nonneg _)) m.1 ((e*σ)^2)
  apply (le_div_iff₀ (sq_pos_of_pos (mul_pos ep sp))).mpr
  rw [mul_comm]
  exact paid.trans m.2
end GTAll.Clocks
