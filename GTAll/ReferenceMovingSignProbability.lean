import GTAll.PrescribedWindowMovingCDF
namespace GTAll.GaussianLimit
open Set Filter Topology MeasureTheory ProbabilityTheory Real

/-- Original weak laws tested at moving open or closed sign thresholds.
The finite laws can have atoms exactly at those thresholds. -/
theorem moving_reference_half_lines {ι : Type*} (l : Filter ι) (μ : ι → ProbabilityMeasure ℝ) {c : ℝ} (cp : 0<c)
    (weak : Tendsto μ l (𝓝 (⟨gaussianReal 0 ⟨c,cp.le⟩,inferInstance⟩ : ProbabilityMeasure ℝ)))
    (v : ι → ℝ) {y : ℝ} (cut : Tendsto v l (𝓝 y)) :
    Tendsto (fun i => (μ i : Measure ℝ).real (Ioi (-v i))) l (𝓝 (standardCDF (y/sqrt c))) ∧
    Tendsto (fun i => (μ i : Measure ℝ).real (Ici (-v i))) l (𝓝 (standardCDF (y/sqrt c))) := by
  let Q := gaussianReal 0 ⟨c,cp.le⟩
  have ac := gaussianReal_absolutelyContinuous (0:ℝ) (show (⟨c,cp.le⟩:NNReal)≠0 from fun hv => cp.ne' (congrArg NNReal.toReal hv))
  have nul (z : ℝ) : Q {z}=0 := ac (measure_singleton z)
  have sp := sqrt_pos.mpr cp
  have push (A : ℝ → Set ℝ) (mono : ∀ {a b : ℝ},a≤b → A b⊆A a)
      (front : ∀ s,frontier (A s)={s}) (value : ∀ s,Q.real (A (-s))=standardCDF (s/sqrt c)) :
      Tendsto (fun i => (μ i : Measure ℝ).real (A (-v i))) l (𝓝 (standardCDF (y/sqrt c))) := by
    let F i (z : ℝ) := (μ i : Measure ℝ).real (A (-(z*sqrt c)))
    have inc i : Monotone (F i) := fun a b h => measureReal_mono (mono (neg_le_neg (mul_le_mul_of_nonneg_right h sp.le)))
    have fixed (z : ℝ) : Tendsto (fun i => F i z) l (𝓝 (standardCDF z)) := by
      have wall : Q (frontier (A (-(z*sqrt c))))=0 := by rw [front]; exact nul _
      have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak wall
      have lim := (ENNReal.tendsto_toReal (measure_ne_top Q _)).comp h
      change Tendsto (fun i => F i z) l (𝓝 (Q.real (A (-(z*sqrt c))))) at lim
      simpa only [value,mul_div_cancel_right₀ _ sp.ne'] using lim
    have h := moving_gaussian_cut F inc fixed (cut.div_const (sqrt c))
    simpa only [F,div_mul_cancel₀ _ sp.ne'] using h
  refine ⟨push Ioi (fun h => Ioi_subset_Ioi h) (fun _ => frontier_Ioi) (fun s => ?_),
    push Ici (fun h => Ici_subset_Ici.mpr h) (fun _ => frontier_Ici) (centered_gaussian_tail cp)⟩
  exact (measureReal_congr (Ioi_ae_eq_Ici' (nul (-s)))).trans (centered_gaussian_tail cp s)

/-- Even an asymmetric physical row may charge both endpoints at finite n.
The entire closed shrinking interval around the moving sign has vanishing mass. -/
theorem moving_reference_small_ball {ι : Type*} (l : Filter ι) (μ : ι → ProbabilityMeasure ℝ) {c : ℝ} (cp : 0<c)
    (weak : Tendsto μ l (𝓝 (⟨gaussianReal 0 ⟨c,cp.le⟩,inferInstance⟩ : ProbabilityMeasure ℝ)))
    (v e : ι → ℝ) {y : ℝ} (cut : Tendsto v l (𝓝 y)) (small : Tendsto e l (𝓝 0)) (en : ∀ᶠ i in l,0≤e i) :
    Tendsto (fun i => (μ i : Measure ℝ).real {z | |v i+z|≤e i}) l (𝓝 0) := by
  have lo := (moving_reference_half_lines l μ cp weak (fun i => v i+e i) (by simpa using cut.add small)).2
  have hi := (moving_reference_half_lines l μ cp weak (fun i => v i-e i) (by simpa using cut.sub small)).1
  have diff := lo.sub hi
  rw [sub_self] at diff
  apply diff.congr'
  filter_upwards [en] with i h
  let left := Ici (-(v i+e i))
  let right := Ioi (-(v i-e i))
  have inc : right⊆left := by intro z hz; change -(v i-e i)<z at hz; change -(v i+e i)≤z; linarith only [hz,h]
  have eq : {z | |v i+z|≤e i}=left \ right := by
    ext z
    change |v i+z|≤e i ↔ -(v i+e i)≤z ∧ ¬ (-(v i-e i)<z)
    rw [abs_le,not_lt]; constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  rw [eq,measureReal_diff inc measurableSet_Ioi]
end GTAll.GaussianLimit
