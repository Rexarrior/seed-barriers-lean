import GTAll.PhaseEnergy
import GTAll.PhysicalExceptional
import GTAll.PrivateAverage

namespace GTAll.Energy
open Finset MeasureTheory GTAll.Revealment GTAll.Service
open Classical
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

private theorem expectation_integrable (p : ι → ℝ) (μ : Measure Ω) (f : Bits ι → Ω → ℝ)
    (integrable : ∀ b,Integrable (f b) μ) :
    Integrable (fun ω => GTAll.Revealment.expect p (fun b => f b ω)) μ :=
  integrable_finset_sum _ (fun b _ => (integrable b).const_mul (mass p b))

theorem phase_energy_integrable (p : ι → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (φ : Bits ι → Ω → ℂ) (m : ∀ b,Measurable (φ b)) (modulus : ∀ b ω,‖φ b ω‖≤1) :
    Integrable (fun ω => dirichlet p (fun b => φ b ω)) μ := by
  apply integrable_finset_sum
  intro e _
  apply Integrable.const_mul
  apply expectation_integrable
  intro x
  apply (integrable_const (μ:=μ) (4:ℝ)).mono'
    (((m (Function.update x e true)).sub (m (Function.update x e false))).norm.pow_const 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall; intro ω
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have h := norm_sub_le (φ (Function.update x e true) ω) (φ (Function.update x e false) ω)
  have bound := add_le_add (modulus (Function.update x e true) ω) (modulus (Function.update x e false) ω)
  exact (pow_le_pow_left₀ (norm_nonneg _) (h.trans bound) 2).trans_eq (by norm_num)

theorem integrated_cap_energy {V : Type*} [Fintype V] [LinearOrder V] (slow : Finset V)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p η main : ℝ} (hp : 0<p) (h1 : p<1)
    (failure : Set (Bits {e // e∈randomEdges slow} × Ω)) (meas : MeasurableSet failure)
    (cap : ((cube (fun _ => p) (fun _ => ⟨hp,h1⟩)).prod μ).real failure ≤ η)
    (φ : Bits {e // e∈randomEdges slow} → Ω → ℂ) (m : ∀ b,Measurable (φ b)) (unit : ∀ b ω,‖φ b ω‖≤1)
    (point : ∀ᵐ ω ∂μ,dirichlet (fun _ => p) (fun b => φ b ω) ≤ main+
      ∑ e,p*(1-p)*GTAll.Revealment.expect (fun _ => p)
        (fun b => if (Function.update b e true,ω)∈failure then 4 else 0)) :
    (∫ ω,dirichlet (fun _ => p) (fun b => φ b ω) ∂μ) ≤ main+2*(Fintype.card V:ℝ)^2*η := by
  let I := randomEdges slow
  let F (x : Bits {e // e∈I}) := {ω | (x,ω)∈failure}
  have mf x : MeasurableSet (F x) := meas.preimage (measurable_const.prodMk measurable_id)
  let f (e : {e // e∈I}) (b : Bits {e // e∈I}) := (F (Function.update b e true)).indicator (fun _ => (4:ℝ))
  have intf e b : Integrable (f e b) μ := (integrable_const _).indicator (mf _)
  let cost (e : {e // e∈I}) (ω : Ω) := p*(1-p)*GTAll.Revealment.expect (fun _ => p) (fun x => f e x ω)
  have inte (e) : Integrable (cost e) μ := (expectation_integrable _ μ _ (intf e)).const_mul _
  have bound := integral_mono_ae (phase_energy_integrable _ μ φ m unit)
    ((integrable_const (μ:=μ) main).add (integrable_finset_sum univ (fun e _ => inte e))) point
  have ie (e : {e // e∈I}) : (∫ ω,cost e ω ∂μ) = 4*(p*(1-p))*GTAll.Revealment.expect (fun _ => p)
      (fun b => μ.real (F (Function.update b e true))) := by
    change (∫ ω,p*(1-p)*GTAll.Revealment.expect (fun _ => p) (fun x => f e x ω) ∂μ)=_
    rw [integral_const_mul,←joint_integral (fun _ => p) (f e) (intf e)]
    have slice (x) : (∫ ω,f e x ω ∂μ)=4*μ.real (F (Function.update x e true)) := by
      change (∫ ω,(F (Function.update x e true)).indicator (fun _ => (4:ℝ)) ω ∂μ)=_
      rw [integral_indicator (mf _),setIntegral_const]
      simp [mul_comm]
    simp only [joint,slice,GTAll.Revealment.expect,mul_sum]
    apply sum_congr rfl; intro x _; ring
  change (∫ ω,dirichlet (fun _ => p) (fun b => φ b ω) ∂μ)≤∫ ω,main+∑ e,cost e ω ∂μ at bound
  have integrated : (∫ ω,main+∑ e,cost e ω ∂μ)=main+∑ e,(∫ ω,cost e ω ∂μ) := by
    rw [integral_add (integrable_const _) (integrable_finset_sum univ (fun e _ => inte e)),
      integral_finset_sum _ (fun e _ => inte e)]
    simp
  rw [integrated] at bound
  simp_rw [ie] at bound
  exact bound.trans (add_le_add_left (original_joint_cap_cost slow hp h1 μ failure meas cap) main)

end GTAll.Energy
