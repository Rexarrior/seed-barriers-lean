import GTAll.ReferenceEnvironmentFilter
import GTAll.ReferenceEmpiricalJointCoefficients

namespace GTAll.Quenched
open MeasureTheory Filter Topology Finset GTAll.Marks

abbrev ReferenceInput (n : ℕ) := (Fin n → ℕ) × (Address n (Fin n) → Bool)
abbrev EnvironmentPoint := (n : ℕ) × ReferenceInput n

noncomputable def referenceEnvironmentLaw (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) (n : ℕ) : Measure (ReferenceInput n) :=
  (Measure.pi (fun _ : Fin n => ν n)).prod (Measure.pi (fun _ : Address n (Fin n) => μ n))

instance (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)] (n : ℕ) :
    IsProbabilityMeasure (referenceEnvironmentLaw ν μ n) := by unfold referenceEnvironmentLaw; infer_instance

noncomputable def empiricalAtom (a : ℕ) (i : EnvironmentPoint) : ℝ :=
  (univ.filter (fun v => i.2.1 v=a)).card
noncomputable def empiricalPower (j : ℕ) (i : EnvironmentPoint) : ℝ :=
  ordinaryPower ((graph i.2.2).induce {v | i.2.1 v=1}) j

/-- Component powers, threshold-two count, and original ordinary count slack all
converge on the changing original graph-and-threshold environment filter. -/
theorem original_environment_limits {d : ℕ → ℝ} {c qmin : ℝ} (cp : 0<c) (qp : 0<qmin)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2}) :
    let P := referenceEnvironmentLaw ν μ
    let l := environmentFilter P
    Tendsto (fun i : EnvironmentPoint => empiricalPower 2 i/i.1) l (𝓝 (1/c)) ∧
    Tendsto (fun i : EnvironmentPoint => empiricalPower 3 i/(i.1*(d i.1)^2)) l (𝓝 (1/c^3)) ∧
    Tendsto (fun i : EnvironmentPoint => empiricalAtom 2 i/(i.1*(ν i.1).real {2})) l (𝓝 1) ∧
    Tendsto (fun i : EnvironmentPoint => d i.1*(1-empiricalAtom 1 i*(d i.1/i.1))) l (𝓝 c) := by
  intro P l
  have joint ε (ep : 0<ε) := original_empirical_coefficients cp qp pos lower upper ν μ label edge two ep
  have project {a : ℝ} (f : EnvironmentPoint → ℝ)
      (incl : ∀ (ε : ℝ) (i : EnvironmentPoint), ε≤|f i-a| →
        (ε≤|empiricalPower 2 i/i.1-1/c| ∨ ε≤|empiricalPower 3 i/(i.1*(d i.1)^2)-1/c^3|) ∨
         ε≤|empiricalAtom 2 i/(i.1*(ν i.1).real {2})-1|) : Tendsto f l (𝓝 a) := by
    apply (environment_limit_iff P f a).mpr
    intro ε ep
    apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ (joint ε ep)
    exact .of_forall (fun n => measureReal_mono (μ:=P n) (fun x hx => incl ε ⟨n,x⟩ hx))
  refine ⟨project _ (fun _ _ h => .inl (.inl h)),project _ (fun _ _ h => .inl (.inr h)),
    project _ (fun _ _ h => .inr h),?_⟩
  apply (environment_limit_iff P _ c).mpr
  intro ε ep
  have rates := component_window_rates pos lower upper
  have lim := rates.2.2.div_const (ε^2)
  rw [zero_div] at lim
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ lim
  filter_upwards [pos,label,eventually_gt_atTop (0:ℕ)] with n dp q nz
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  let v := (d n)^3/n
  have vp : 0<v := by dsimp [v]; positivity
  let s := Real.sqrt v
  have sp : 0<s := Real.sqrt_pos.mpr vp
  let D := {R : Fin n → ℕ | ε≤|d n*(1-((univ.filter (fun i => R i=1)).card:ℝ)*(d n/n))-c|}
  have a := ordinary_slack_scale n nz (ν n) cp.le dp (div_pos ep sp) q
  change (Measure.pi (fun _ : Fin n => ν n)).real {R | ε/s*s≤_}≤1/(ε/s)^2 at a
  rw [div_mul_cancel₀ _ sp.ne'] at a
  have e : {x : ReferenceInput n | ε≤|d n*(1-empiricalAtom 1 ⟨n,x⟩*(d n/n))-c|}=D ×ˢ Set.univ := by
    ext x; simp [D,empiricalAtom]
  change (P n).real {x : ReferenceInput n | ε≤|d n*(1-empiricalAtom 1 ⟨n,x⟩*(d n/n))-c|}≤_
  rw [e,show P n=(Measure.pi (fun _ : Fin n => ν n)).prod (Measure.pi (fun _ : Address n (Fin n) => μ n)) from rfl,measureReal_prod_prod,measureReal_univ_eq_one,mul_one]
  apply a.trans_eq
  rw [div_pow,one_div_div,Real.sq_sqrt vp.le]

end GTAll.Quenched
