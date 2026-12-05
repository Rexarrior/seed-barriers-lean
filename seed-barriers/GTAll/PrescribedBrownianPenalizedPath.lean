import GTAll.PrescribedBrownianGrowth
import GTAll.PrescribedSequentialPathLimit
namespace GTAll.Prescribed
open Set Filter Topology Real MeasureTheory ProbabilityTheory

/-- The half-line suffices: extend negative times by the value at zero
and derive the quadratic envelope from continuity and subquadratic growth. -/
theorem penalized_halfline_minimum_limit (f : ℝ → ℝ) (ct : ContinuousOn f (Ici 0))
    (growth : Tendsto (fun t : ℝ => f t/t^2) atTop (𝓝 0)) :
    Tendsto (fun l : ℝ => sInf ((fun t => f t+l^(3/2:ℝ)*(t-1)^2/2) '' Ici 0)) atTop (𝓝 (f 1)) := by
  let g (t : ℝ) := f (max t 0)
  have cont : Continuous g := ct.comp_continuous (continuous_id.max continuous_const) (fun r : ℝ => (show 0≤max r 0 from le_max_right r 0))
  obtain ⟨R,large⟩ := eventually_atTop.mp (growth.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)|<1)))
  let T := max R 2
  have joined : (Icc (2:ℝ) T).Nonempty := ⟨2,le_rfl,le_max_right _ _⟩
  obtain ⟨u,_,big⟩ := isCompact_Icc.exists_isMaxOn joined cont.abs.continuousOn
  have bound : ∃ C : ℝ,∀ r≥2,|g r|≤C*r^2 := by
    refine ⟨max 1 |g u|,?_⟩
    intro r rp
    have unit : 1≤r^2 := by nlinarith only [sq_nonneg (r-2),rp]
    by_cases hi : T≤r
    · have lim := large r ((le_max_left _ _).trans hi)
      change |f r/r^2|<1 at lim
      rw [abs_div,abs_of_nonneg (sq_nonneg r),div_lt_iff₀ (by linarith only [unit]),one_mul] at lim
      have c := mul_le_mul_of_nonneg_right (le_max_left 1 |g u|) (sq_nonneg r)
      simpa only [g,max_eq_left (by linarith : 0≤r),one_mul] using lim.le.trans (by simpa only [one_mul] using c)
    · have top := big (show r∈Icc (2:ℝ) T from ⟨rp,le_of_not_ge hi⟩)
      exact top.trans ((le_max_right _ _).trans (le_mul_of_one_le_right ((zero_le_one' ℝ).trans (le_max_left _ _)) unit))
  have pen := sequential_global_path_minimum g cont bound
  have eq (l : ℝ) : ((fun t => g t+l^(3/2:ℝ)*(t-1)^2/2) '' Ici 0)=
      (fun t => f t+l^(3/2:ℝ)*(t-1)^2/2) '' Ici 0 := by
    apply image_congr
    intro t ht
    simp only [g,max_eq_left (show 0≤t from ht)]
  simpa only [eq,g,max_eq_left zero_le_one] using pen

/-- The penalized infimum in the large positive parameter proof converges
to the actual time-one Brownian coordinate almost surely. The quadratic
envelope follows from the finite coordinate laws of the process. -/
theorem original_brownian_penalized_minimum_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t))
    (ct : ∀ᵐ ω ∂P,ContinuousOn (fun t => B t ω) (Ici 0))
    (law : ∀ T,0<T → P.map (B T)=gaussianReal 0 T.toNNReal)
    (gauss : ∀ T,0<T → ∀ t∈Icc 0 T,P.map (fun ω => B T ω-B t ω)=gaussianReal 0 (T-t).toNNReal)
    (future : ∀ T,0<T → ∀ t∈Icc 0 T,∀ (I : Type) [Fintype I] (s : I → ℝ), (∀ i,s i∈Icc 0 t) →
      IndepFun (fun ω i => B (s i) ω) (fun ω => B T ω-B t ω) P) :
    ∀ᵐ ω ∂P,Tendsto (fun l : ℝ => sInf ((fun r => B r ω+l^(3/2:ℝ)*(r-1)^2/2) '' Ici 0)) atTop (𝓝 (B 1 ω)) := by
  filter_upwards [ct,gaussian_path_subquadratic P B bm ct law gauss future] with ω cont growth
  exact penalized_halfline_minimum_limit (fun r => B r ω) cont growth
end GTAll.Prescribed
