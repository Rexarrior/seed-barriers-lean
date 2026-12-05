import GTAll.PrescribedWindowMaximizer

namespace GTAll.Prescribed
open Filter Topology Set Real MeasureTheory GTAll.Rows GTAll.ERCenter

/-- Both signs of the empirical branching deficit, at a common threshold in d.
The displacement of the Brownian coordinate is uniform in the seed budget
and in every accessible maximizer. -/
theorem sequential_center_displacement (c C q β : ℝ) (qp : 0<q) (βp : 0<β) (βq : β<q) (β1 : β<1) :
    ∃ E>0,∀ᶠ d : ℝ in atTop,∀ n : ℕ,0<n → ∀ j : Fin n → ℕ,
    (∀ i,0<j i) → mean (fun i => (j i:ℝ))=d → (∀ i,|(j i:ℝ)-d|≤C*sqrt d) →
    ∀ ν : Measure ℕ,[IsProbabilityMeasure ν] → ν.real {0}=0 → ν.real {1}=(1-c/d)/d → q≤ν.real {2} →
    let g := thresholdCDF ν
    let F := response j d g
    let B := b j d g
    let K' := K j d g
    let A := ((n:ℝ)/K')^((3:ℝ)⁻¹)
    let lam := B*A
    ∀ z∈Icc 0 β,(∀ y∈Icc 0 β,GTAll.barrier F y≤GTAll.barrier F z) →
      ∀ a : ℝ,|((a-n*GTAll.barrier F z)/A+(max lam 0)^2/2)-a/A|≤E*|lam|^3/(A*d) := by
  obtain ⟨ε,m,k,D,E,_,_,kp,_,Ep,base⟩ := prescribed_barrier c C q β qp βp βq β1
  refine ⟨E/2,half_pos Ep,?_⟩
  filter_upwards [base,eventually_gt_atTop (0:ℝ)] with d all dp
  intro n np j jp avg env ν _ zero one two g F B K' A lam z zm mx a
  letI : Nonempty (Fin n) := ⟨⟨0,np⟩⟩
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have law := (threshold_law_of_atoms ν zero one two).1
  have info : ListData c C q d j g := ⟨jp,avg,env,law.zero,law.support,
    (fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)),law.first,law.second⟩
  obtain ⟨lo,_,_,_,_,_,v,spec,rate⟩ := all j g info
  have eq : z=v := by
    by_contra ne
    exact (not_lt_of_ge (mx v spec.mem)) (spec.max z zm ne)
  subst z
  have Kp : 0<K' := (mul_pos kp (sq_pos_of_pos dp)).trans_le lo
  have Ap : 0<A := rpow_pos_of_pos (div_pos nr Kp) _
  have ac : A^3=(n:ℝ)/K' := rpow_inv_natCast_pow (div_pos nr Kp).le (by decide : 3≠0)
  have nval : (n:ℝ)=A^3*K' := ((eq_div_iff Kp.ne').mp ac).symm
  by_cases bp : 0<B
  · have lp : 0<lam := mul_pos bp Ap
    have estimate := (rate bp).2
    have id : (a-n*GTAll.barrier F v)/A+(max lam 0)^2/2-a/A =
        -((lam^2/2)*(GTAll.barrier F v/(B^2/(2*K'))-1)) := by
      rw [max_eq_left lp.le,nval]
      dsimp only [lam]; field_simp [bp.ne',Ap.ne',Kp.ne']; ring
    rw [id,abs_neg,abs_mul,abs_of_nonneg (by positivity : 0≤lam^2/2)]
    apply (mul_le_mul_of_nonneg_left estimate (by positivity : 0≤lam^2/2)).trans_eq
    rw [abs_of_pos lp]; dsimp only [lam]
    field_simp [Ap.ne',dp.ne']; ring
  · have bn := le_of_not_gt bp
    have ln : lam≤0 := mul_nonpos_of_nonpos_of_nonneg bn Ap.le
    have bar : GTAll.barrier F v=0 := (spec.nonpos bn).2
    rw [bar,max_eq_right ln,mul_zero,sub_zero,zero_pow (by decide : 2≠0),zero_div,add_zero,sub_self,abs_zero]
    positivity

end GTAll.Prescribed
