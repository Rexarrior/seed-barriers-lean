import GTAll.PhaseEnergy
import GTAll.ConditionalGaussianSmoothing
namespace GTAll.Quenched
open MeasureTheory Filter Topology Real Set GTAll.Energy

/-- Step approximation of the unit phase. Its increments only test
one-sided cuts, preserving the same environment at every cut. -/
noncomputable def phaseCutGrid (t a h : ℝ) : ℕ → ℝ → ℂ
  | 0 => fun _ => unitPhase t 1 a
  | N+1 => fun x => phaseCutGrid t a h N x+
      (Ioi (a+N*h)).indicator (fun _ => unitPhase t 1 (a+(N+1)*h)-unitPhase t 1 (a+N*h)) x

private theorem phaseCutGrid_right (t a h x : ℝ) (hn : 0≤h) (N : ℕ) (hi : a+N*h<x) :
    phaseCutGrid t a h N x=unitPhase t 1 (a+N*h) := by
  induction N with
  | zero => simp [phaseCutGrid]
  | succ n ih =>
    have side : a+(n:ℝ)*h<x := by push_cast at hi; linarith
    simp only [phaseCutGrid,indicator_of_mem (show x∈Ioi (a+n*h) from side),ih side,Nat.cast_succ]
    abel

/-- Mesh phase error on the interval and a global bound, including
both unbounded tails and endpoints. -/
theorem phaseCutGrid_bounds (t a h : ℝ) (hn : 0≤h) (N : ℕ) :
    (∀ x,∃ y,phaseCutGrid t a h N x=unitPhase t 1 y) ∧
    ∀ x∈Icc a (a+N*h),‖phaseCutGrid t a h N x-unitPhase t 1 x‖≤|t| * h := by
  induction N with
  | zero =>
    refine ⟨fun _ => ⟨a,rfl⟩,?_⟩
    intro x hx
    have eq : x=a := le_antisymm (by simpa using hx.2) hx.1
    simp [eq,phaseCutGrid,mul_nonneg (abs_nonneg t) hn]
  | succ n ih =>
    have right (x : ℝ) (hi : a+n*h<x) : phaseCutGrid t a h (n+1) x=unitPhase t 1 (a+(n+1)*h) := by
      simp only [phaseCutGrid,indicator_of_mem (show x∈Ioi (a+n*h) from hi),phaseCutGrid_right t a h x hn n hi]
      abel
    have left (x : ℝ) (hi : x≤a+n*h) : phaseCutGrid t a h (n+1) x=phaseCutGrid t a h n x := by
      simp only [phaseCutGrid,indicator_of_not_mem (show x∉Ioi (a+n*h) from not_lt.mpr hi),add_zero]
    constructor
    · intro x
      rcases le_or_gt x (a+n*h) with before|after
      · rw [left x before]; exact ih.1 x
      · exact ⟨_,right x after⟩
    · intro x hx
      rcases le_or_gt x (a+n*h) with before|after
      · rw [left x before]; exact ih.2 x ⟨hx.1,before⟩
      · rw [right x after]
        have bound := phase_distance t 1 (a+(n+1)*h) x
        rw [div_one,abs_mul,abs_of_nonneg (sub_nonneg.mpr (by simpa only [Nat.cast_succ] using hx.2))] at bound
        exact bound.trans (mul_le_mul_of_nonneg_left (by linarith only [after] : a+((n:ℝ)+1)*h-x≤h) (abs_nonneg _))

theorem phaseCutGrid_integrable (P : Measure ℝ) [IsProbabilityMeasure P] (t a h : ℝ) (N : ℕ) :
    Integrable (phaseCutGrid t a h N) P := by
  induction N with
  | zero => exact integrable_const _
  | succ n ih => exact ih.add ((integrable_const _).indicator measurableSet_Ioi)

/-- Convergence of the exact expected finite mesh phase on any filter
from convergence of the one-sided cut probabilities at its grid points. -/
theorem phaseCutGrid_limit {I : Type*} (l : Filter I) (μ : I → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (P : Measure ℝ) [IsProbabilityMeasure P] (t a h : ℝ)
    (cdf : ∀ x : ℝ,Tendsto (fun i => (μ i).real (Iic x)) l (𝓝 (P.real (Iic x)))) (N : ℕ) :
    Tendsto (fun i => ∫ x,phaseCutGrid t a h N x ∂μ i) l (𝓝 (∫ x,phaseCutGrid t a h N x ∂P)) := by
  induction N with
  | zero => simpa [phaseCutGrid] using (tendsto_const_nhds (x:=unitPhase t 1 a) (f:=l))
  | succ n ih =>
    let b := a+(n:ℝ)*h
    let v := unitPhase t 1 (a+((n:ℝ)+1)*h)-unitPhase t 1 b
    have eval (M : Measure ℝ) [IsProbabilityMeasure M] : (∫ x,phaseCutGrid t a h (n+1) x ∂M)=
        (∫ x,phaseCutGrid t a h n x ∂M)+(1-M.real (Iic b)) • v := by
      have comp : M.real (Ioi b)=1-M.real (Iic b) := by
        simpa only [compl_Iic,measureReal_univ_eq_one] using (measureReal_compl (μ:=M) (s:=Iic b) measurableSet_Iic)
      change (∫ x,phaseCutGrid t a h n x+(Ioi b).indicator (fun _ => v) x ∂M)=_
      rw [integral_add (phaseCutGrid_integrable M t a h n) ((integrable_const _).indicator measurableSet_Ioi),
        integral_indicator measurableSet_Ioi,setIntegral_const,comp]
    simp_rw [eval]
    exact ih.add (((tendsto_const_nhds (x:=(1:ℝ))).sub (cdf b)).smul_const v)
end GTAll.Quenched
