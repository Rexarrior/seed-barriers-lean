import GTAll.PrescribedParabolicParameterContinuity
import GTAll.PrescribedGlobalSurvival
import GTAll.PrescribedFutureCoordinates
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace GTAll.Prescribed
open Set Filter Topology Real MeasureTheory ProbabilityTheory

/-- Joint continuity of the printed infinite-horizon persistence probability
at every positive height, with an arbitrary converging slope sequence.
The zero-atom statement follows from the finite Gaussian future coordinates
and global attainment rather than an assumed law for the minimum. -/
theorem brownian_persistence_parameter_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t))
    (paths : ∀ᵐ ω ∂P,(ContinuousOn (fun t => B t ω) (Ici 0) ∧
      Tendsto (fun t => B t ω/t^2) atTop (𝓝 0)) ∧ B 0 ω=0)
    (gauss : ∀ h,0<h → P.map (B h)=gaussianReal 0 h.toNNReal)
    (future : ∀ h,0<h → ∀ (I : Type) [Fintype I] (t : I → ℝ), (∀ i,h≤t i) →
      IndepFun (fun ω i => B (t i) ω-B h ω) (B h) P)
    (x ℓ : ℝ) (xp : 0<x) (y b : ℕ → ℝ) (height : Tendsto y atTop (𝓝 x)) (slope : Tendsto b atTop (𝓝 ℓ)) :
    Tendsto (fun n => parabolicSurvival P B (y n) (b n)) atTop (𝓝 (parabolicSurvival P B x ℓ)) := by
  classical
  let m (a l : ℝ) (ω : Ω) := sInf ((fun t : ℝ => a+B t ω-l*t+t^2/2) '' Ici 0)
  let A (a l : ℝ) := if 0<a then {ω | 0<m a l ω} else ∅
  let S (a l : ℝ) := toMeasurable P (A a l)
  have regular (a l : ℝ) : NullMeasurableSet (A a l) P := by
    by_cases ap : 0<a
    · rw [show A a l={ω | 0<m a l ω} from if_pos ap]
      exact (compact_to_global_survival P B bm a l ap (paths.mono fun _ p => p.1)).1
    · simp [A,ap]
  have repr (a l : ℝ) : S a l=ᵐ[P] A a l := (regular a l).toMeasurable_ae_eq
  have value (a l : ℝ) : parabolicSurvival P B a l=∫ ω,(S a l).indicator (fun _ => (1:ℝ)) ω ∂P := by
    have iz : (∫ ω,(S a l).indicator (fun _ => (1:ℝ)) ω ∂P)=P.real (S a l) := integral_indicator_one (measurableSet_toMeasurable ..)
    rw [iz,measureReal_congr (repr a l)]
    by_cases ap : 0<a <;> simp [parabolicSurvival,A,m,ap]
  have avoid : P {ω | m x ℓ ω=0}=0 := by
    apply parabolic_global_zero_from_compacts P B x ℓ (paths.mono fun _ h => h.1)
    intro k
    let R := (k:ℝ)+1
    let g (t : ℝ) := x-ℓ*t+t^2/2
    have same (ω : Ω) : (fun t : ℝ => x+B t ω-ℓ*t+t^2/2)=(fun t => B t ω+g t) := by
      funext t; dsimp only [g]; ring
    simp_rw [same]
    apply compact_gaussian_drift_avoids_zero P B bm g (show 0<R by dsimp only [R]; positivity)
    · exact paths.mono fun _ p => ⟨p.1.1.mono (fun _ h => h.1),p.2⟩
    · exact ((continuous_const.sub (continuous_const.mul continuous_id)).add ((continuous_id.pow 2).div_const 2)).continuousOn
    · simpa [g] using xp
    · exact fun h hh => gauss h hh.1
    · exact fun h hh I _ t ub => future h hh.1 I t (fun i => (ub i).1)
  have nz : ∀ᵐ ω ∂P,m x ℓ ω≠0 := by rw [ae_iff]; simpa only [not_not] using avoid
  have all : ∀ᵐ ω ∂P,∀ n : ℕ,(ω∈S (y n) (b n))=(ω∈A (y n) (b n)) := ae_all_iff.mpr (fun n => repr _ _)
  simp_rw [value]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun k => (measurable_const.indicator (measurableSet_toMeasurable ..)).aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall (fun ω => by
      change ‖(S (y k) (b k)).indicator (fun _ => (1:ℝ)) ω‖≤1
      by_cases h : ω∈S (y k) (b k)
      · rw [Set.indicator_of_mem h]; norm_num
      · rw [Set.indicator_of_not_mem h]; norm_num))
  filter_upwards [paths,all,repr x ℓ,nz] with ω p versions target nonzero
  have targetEq : (ω∈S x ℓ)=(ω∈A x ℓ) := target
  have lim := global_parabolic_parameter_limit (fun t => B t ω) p.1.1 p.1.2 x ℓ y b height slope
  change Tendsto (fun n => m (y n) (b n) ω) atTop (𝓝 (m x ℓ ω)) at lim
  have stable : ∀ᶠ n in atTop,(ω∈S (y n) (b n)) ↔ ω∈S x ℓ := by
    rcases lt_or_gt_of_ne nonzero with neg|pos
    · filter_upwards [lim.eventually (gt_mem_nhds neg),height.eventually (lt_mem_nhds xp)] with n h yn
      rw [versions n,targetEq]
      simp [A,yn,xp,not_lt.mpr h.le,not_lt.mpr neg.le]
    · filter_upwards [lim.eventually (lt_mem_nhds pos),height.eventually (lt_mem_nhds xp)] with n h yn
      rw [versions n,targetEq]
      simp [A,yn,xp,h,pos]
  apply Filter.Tendsto.congr' (f₁:=fun _ => (S x ℓ).indicator (fun _ => (1:ℝ)) ω) _ tendsto_const_nhds
  filter_upwards [stable] with n eq
  change (S x ℓ).indicator (fun _ => (1:ℝ)) ω=(S (y n) (b n)).indicator (fun _ => (1:ℝ)) ω
  simp only [Set.indicator_apply,eq]
end GTAll.Prescribed
