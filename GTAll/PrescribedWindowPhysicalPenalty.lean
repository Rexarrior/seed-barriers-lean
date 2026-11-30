import GTAll.PrescribedWindowBarrierPenalty
import GTAll.PrescribedWindowMaximizer

namespace GTAll.Prescribed
open MeasureTheory Filter Set Real GTAll.Rows GTAll.ERCenter

/-- Both inequalities of eq:pw-penalty with the empirical response and genuine
accessible maximizer. Uniformity is in n, the degree list, law, maximizer,
budget, and scaled time, after fixing the paper constants and taking d large. -/
theorem original_positive_deficit_penalty (c C q β : ℝ) (qp : 0<q) (βp : 0<β) (βq : β<q) (β1 : β<1) :
    ∀ᶠ d : ℝ in atTop,∀ n : ℕ,0<n → ∀ (j : Fin n → ℕ),
    (∀ i,0<j i) → mean (fun i => (j i:ℝ))=d → (∀ i,|(j i:ℝ)-d|≤C*sqrt d) →
    ∀ ν : Measure ℕ,[IsProbabilityMeasure ν] →
    ν.real {0}=0 → ν.real {1}=(1-c/d)/d → q≤ν.real {2} →
    let g := thresholdCDF ν
    let F := response j d g
    let B := b j d g
    let A := K j d g
    let t := B/A
    let σ := d*sqrt (n*t)
    let D (a s : ℝ) := n*d*(1-s*t)*GTAll.drift F (a/n) (s*t)
    ∀ z∈Icc 0 β,(∀ y∈Icc 0 β,GTAll.barrier F y≤GTAll.barrier F z) → 0<B →
    let α := GTAll.barrier F z
    D (n*α) (z/t)=0 ∧ ∀ (a X : ℝ),let x := (a-n*α)/sqrt (n*t)
      |x|≤X → ∀ s∈Icc 0 16,sqrt (n*B^3/A)*(s-z/t)^2/16≤D (n*α) s/σ ∧
        |(D a s-D (n*α) s)/σ-x|≤48*X*t := by
  obtain ⟨ε,m,k₀,D₀,E,εp,_,kp,Dp,_,p⟩ := prescribed_barrier c C q β qp βp βq β1
  filter_upwards [p,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (12*D₀),eventually_ge_atTop (2*ε),
    eventually_ge_atTop (16*D₀/(ε*k₀))] with d h d1 db de dk
  intro n np j jp avg env ν _ zero one two g F B A t σ D z zm mx bp α
  letI : Nonempty (Fin n) := ⟨⟨0,np⟩⟩
  have dp : 0<d := zero_lt_one.trans_le d1
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have law := (threshold_law_of_atoms ν zero one two).1
  have model : ListData c C q d j g := ⟨jp,avg,env,law.zero,law.support,
    (fun _ _ h' => measureReal_mono (Iic_subset_Iic.mpr h')),law.first,law.second⟩
  obtain ⟨alo,_,hi,curv,_,_,v,spec,_⟩ := h j g model
  have eq : z=v := by
    by_contra ne
    exact (not_lt_of_ge (mx v spec.mem)) (spec.max z zm ne)
  have atZ : Barrier β (ε/d) B A F z := by simpa only [eq] using spec
  have kp' : 0<A := (mul_pos kp (sq_pos_of_pos dp)).trans_le alo
  have tp : 0<t := div_pos bp kp'
  have wp := sqrt_pos.mpr (mul_pos nr tp)
  have bound : B*d≤D₀ := (le_div_iff₀ dp).mp ((le_abs_self B).trans hi)
  have smallB : B≤1/12 := by
    apply (le_of_mul_le_mul_right _ dp)
    linarith only [bound,db]
  have d2 : d≤d^2 := by nlinarith only [mul_nonneg dp.le (sub_nonneg.mpr d1)]
  have outer : 16*D₀≤(ε*k₀)*d := (div_le_iff₀ (mul_pos εp kp)).mp dk |>.trans_eq (mul_comm _ _)
  have strip : 16*t≤ε/d := by
    apply (le_div_iff₀ dp).mpr
    change 16*(B/A)*d≤ε
    rw [show 16*(B/A)*d=(16*(B*d))/A by ring]
    apply (div_le_iff₀ kp').mpr
    calc 16*(B*d)≤16*D₀ := by linarith only [bound]
         _ ≤ (ε*k₀)*d := outer
         _ ≤ (ε*k₀)*d^2 := mul_le_mul_of_nonneg_left d2 (mul_pos εp kp).le
         _ ≤ ε*A := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left alo εp.le
  have early : 16*t≤1/2 := strip.trans ((div_le_iff₀ dp).mpr (by linarith only [de]))
  have jets := response_jets model
  have prop := probability_properties dp avg jp model.zero model.bounded model.monotone
  constructor
  · dsimp only [D]
    rw [div_mul_cancel₀ _ tp.ne',mul_div_cancel_left₀ _ nr.ne',(atZ.positive bp).2.1,mul_zero]
  · intro a X x coord s sm
    have test := positive_deficit_penalty nr dp bp smallB kp' atZ (response_smooth j d g 3) prop.1
      (by simpa only [iteratedDeriv_one] using jets.1) curv sm strip early coord
    have budget : n*α+x*sqrt (n*t)=a := by dsimp only [x]; rw [div_mul_cancel₀ _ wp.ne']; ring
    have shift := test.2
    change |(D (n*α+x*sqrt (n*t)) s-D (n*α) s)/σ-x|≤48*X*t at shift
    rw [budget] at shift
    exact ⟨test.1,shift⟩

end GTAll.Prescribed
