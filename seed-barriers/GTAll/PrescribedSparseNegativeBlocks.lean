import GTAll.PrescribedBrownianSurvivalUpper
namespace GTAll.Prescribed
open Filter Topology Set MeasureTheory ProbabilityTheory Finset

/-- An almost-sure negative observation from independent block
increments. The remainder in each observation need only vanish in
probability after normalization, and can depend on all the increments. -/
theorem sparse_negative_observation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z error : ℕ → Ω → ℝ) (level : ℝ)
    (indep : iIndepFun Z P) {p : ℝ} (pn : 0≤p) (p1 : p<1)
    (miss : ∀ k,P.real ((Z k) ⁻¹' Ici (-level))≤p)
    (small : Tendsto (fun k => P.real {ω | level≤error k ω}) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∃ k,Z k ω+error k ω<0 := by
  classical
  let F := {ω | ¬∃ k,Z k ω+error k ω<0}
  let bad (k : ℕ) := {ω | level≤error k ω}
  have charge (k m : ℕ) {η : ℝ} (hη : ∀ j≥k,P.real (bad j)≤η) :
      P.real F≤p^m+m*η := by
    let S := Finset.Ico k (k+m)
    let A := ⋂ j∈S,(Z j) ⁻¹' Ici (-level)
    let E := ⋃ j∈S,bad j
    have card : S.card=m := by simp [S]
    have cover : F⊆A∪E := by
      intro ω cond
      by_cases outside : ω∈E
      · exact Or.inr outside
      · left
        apply mem_iInter₂.mpr
        intro j member
        have tiny : error j ω<level := lt_of_not_ge (fun ge => outside (mem_iUnion₂.mpr ⟨j,member,ge⟩))
        have live : 0≤Z j ω+error j ω := not_lt.mp (fun neg => cond ⟨j,neg⟩)
        change -level≤Z j ω
        linarith only [tiny,show 0≤Z j ω+error j ω from live]
    have first : P.real A≤p^m := by
      have prod := indep.measure_inter_preimage_eq_mul S (sets:=fun _ => Ici (-level)) (fun _ _ => measurableSet_Ici)
      change (P (⋂ j∈S,(Z j) ⁻¹' Ici (-level))).toReal≤_
      rw [prod,ENNReal.toReal_prod]
      calc
        _ ≤ ∏ _j∈S,p := Finset.prod_le_prod (fun _ _ => ENNReal.toReal_nonneg) (fun j _ => miss j)
        _ = _ := by simp [card]
    have others : P.real E≤m*η := calc
      _ ≤ ∑ j∈S,P.real (bad j) := measureReal_biUnion_finset_le S bad
      _ ≤ ∑ _j∈S,η := sum_le_sum (fun j hj => hη j (Finset.mem_Ico.mp hj).1)
      _ = _ := by simp [card,nsmul_eq_mul]
    exact (measureReal_mono (μ:=P) cover).trans ((measureReal_union_le _ _).trans (add_le_add first others))
  have bound (m : ℕ) : P.real F≤p^m := by
    apply le_of_forall_pos_le_add
    intro ε ep
    let η := ε/((m:ℝ)+1)
    have den : 0<(m:ℝ)+1 := by positivity
    have good := small.eventually (gt_mem_nhds (show 0<η from div_pos ep den))
    obtain ⟨k,hk⟩ := eventually_atTop.mp good
    have base := charge k m (η:=η) (fun j hj => (hk j hj).le)
    have paid : (m:ℝ)*η≤ε := by
      calc _ ≤ ((m:ℝ)+1)*η := mul_le_mul_of_nonneg_right (by linarith) (div_nonneg ep.le den.le)
           _ = ε := by dsimp only [η]; field_simp
    linarith only [paid,base]
  have vanish := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one pn p1) bound
  rw [ae_iff]
  exact (measureReal_eq_zero_iff (measure_ne_top P F)).mp (le_antisymm vanish measureReal_nonneg)
end GTAll.Prescribed
