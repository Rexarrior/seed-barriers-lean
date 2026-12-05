import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

namespace GTAll.GaussianLimit
open Filter Topology MeasureTheory Complex Submodule
open scoped Real

noncomputable def periodicAverage {T : ℝ} (μ : Measure ℝ) (f : C(AddCircle T,ℂ)) :=
  ∫ x : ℝ,f (x : AddCircle T) ∂μ

theorem periodic_integrable {T : ℝ} [Fact (0<T)] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : C(AddCircle T,ℂ)) : Integrable (fun x : ℝ => f (x : AddCircle T)) μ :=
  (integrable_const ‖f‖).mono' (f.continuous.comp (AddCircle.continuous_mk' T)).aestronglyMeasurable
    (.of_forall fun x => f.norm_coe_le_norm (x : AddCircle T))

theorem periodic_contraction {T : ℝ} [Fact (0<T)] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f g : C(AddCircle T,ℂ)) : dist (periodicAverage μ f) (periodicAverage μ g)≤dist f g := by
  simp only [dist_eq_norm,periodicAverage]
  rw [←integral_sub (periodic_integrable μ f) (periodic_integrable μ g)]
  simpa only [measureReal_univ_eq_one,mul_one] using
    (norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun x : ℝ => f (x : AddCircle T)-g (x : AddCircle T))
      (.of_forall fun x => (f-g).norm_coe_le_norm (x : AddCircle T)))

theorem periodic_fourier_average {T : ℝ} (μ : Measure ℝ) (j : ℤ) :
    periodicAverage μ (@fourier T j)=charFun μ (2*Real.pi*j/T) := by
  rw [periodicAverage,charFun_apply_real]
  apply integral_congr_ae
  refine .of_forall (fun x => ?_)
  dsimp only
  rw [fourier_coe_apply]
  push_cast
  congr 1
  ring

/-- Characteristic convergence at real frequencies gives convergence on
every continuous periodic test, proved using uniform Fourier density on
the circle of the chosen period. -/
theorem periodic_test_limit {T : ℝ} [Fact (0<T)] (μ : ℕ → Measure ℝ) (ν : Measure ℝ)
    [∀ n,IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (chars : ∀ t : ℝ,Tendsto (fun n => charFun (μ n) t) atTop (𝓝 (charFun ν t)))
    (f : C(AddCircle T,ℂ)) :
    Tendsto (fun n => periodicAverage (μ n) f) atTop (𝓝 (periodicAverage ν f)) := by
  let good := fun g : C(AddCircle T,ℂ) =>
    Tendsto (fun n => periodicAverage (μ n) g) atTop (𝓝 (periodicAverage ν g))
  let P := span ℂ (Set.range (@fourier T))
  have test (g : C(AddCircle T,ℂ)) (hg : g∈P) : good g := by
    induction hg using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      simpa only [good,periodic_fourier_average] using chars (2*Real.pi*j/T)
    | zero =>
      simpa only [good,periodicAverage,ContinuousMap.zero_apply,integral_zero] using
        (tendsto_const_nhds (x:=(0:ℂ)) (f:=atTop (α:=ℕ)))
    | add a b _ _ ha hb =>
      have eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
          periodicAverage ρ (a+b)=periodicAverage ρ a+periodicAverage ρ b :=
        integral_add (periodic_integrable ρ a) (periodic_integrable ρ b)
      simpa only [good,eq] using ha.add hb
    | smul z a _ ha =>
      have eq (ρ : Measure ℝ) : periodicAverage ρ (z • a)=z*periodicAverage ρ a := by
        exact integral_const_mul z _
      simpa only [good,eq] using (tendsto_const_nhds (x:=z)).mul ha
  have dense : f∈closure (P : Set C(AddCircle T,ℂ)) := by
    rw [←Submodule.topologicalClosure_coe]
    change f∈(span ℂ (Set.range (@fourier T))).topologicalClosure
    rw [span_fourier_closure_eq_top]
    trivial
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨g,hg,near⟩ := Metric.mem_closure_iff.mp dense (ε/4) (by positivity)
  have limit := Metric.tendsto_nhds.mp (test g hg) (ε/4) (by positivity)
  filter_upwards [limit] with n approx
  have a := periodic_contraction (μ n) f g
  have b := periodic_contraction ν g f
  rw [dist_comm g f] at b
  calc
    dist (periodicAverage (μ n) f) (periodicAverage ν f) ≤
        dist (periodicAverage (μ n) f) (periodicAverage (μ n) g)+
        dist (periodicAverage (μ n) g) (periodicAverage ν g)+
        dist (periodicAverage ν g) (periodicAverage ν f) :=
      (dist_triangle _ _ _).trans (add_le_add_right (dist_triangle _ _ _) _)
    _ < ε := by linarith only [a,b,near,approx,ep]

end GTAll.GaussianLimit
