import GTAll.PrescribedWindowMovingCDF

namespace GTAll.GaussianLimit
open MeasureTheory Filter Topology Set

/-- Convert the physical extinction sandwich into two half-line bounds.
The low queue, its leading height, and its random safety radius all use
the same sample. No independence or density of the finite heights is used. -/
theorem finite_survival_sign_price {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (survive : Set Ω) (low height radius : Ω → ℝ) (x δ : ℝ) (dp : 0<δ)
    (sign : ∀ᵐ z ∂P,(radius z<low z → z∈survive) ∧ (z∈survive → -radius z≤low z)) :
    let error := P.real {z | δ≤|low z-(x+height z)|}+P.real {z | δ≤radius z}
    P.real {z | -(x-3*δ)≤height z}-error≤P.real survive ∧
      P.real survive≤P.real {z | -(x+3*δ)≤height z}+error := by
  intro error
  let B := {z | δ≤|low z-(x+height z)|}
  let E := {z | δ≤radius z}
  let L := {z | -(x-3*δ)≤height z}
  let U := {z | -(x+3*δ)≤height z}
  have first : ∀ᵐ z ∂P,z∈L → z∈survive∪(B∪E) := by
    filter_upwards [sign] with z hz
    intro hl
    by_cases b : z∈B
    · exact Or.inr (Or.inl b)
    by_cases e : z∈E
    · exact Or.inr (Or.inr e)
    change ¬ δ≤|low z-(x+height z)| at b
    have near := (abs_lt.mp (lt_of_not_ge b)).1
    exact Or.inl (hz.1 (by change -(x-3*δ)≤height z at hl; change ¬ δ≤radius z at e; linarith only [hl,near,e,dp]))
  have second : ∀ᵐ z ∂P,z∈survive → z∈U∪(B∪E) := by
    filter_upwards [sign] with z hz
    intro live
    by_cases b : z∈B
    · exact Or.inr (Or.inl b)
    by_cases e : z∈E
    · exact Or.inr (Or.inr e)
    change ¬ δ≤|low z-(x+height z)| at b
    have near := (abs_lt.mp (lt_of_not_ge b)).2
    have hit := hz.2 live
    apply Or.inl
    change -(x+3*δ)≤height z
    change ¬ δ≤radius z at e
    linarith only [hit,e,near,dp]
  have f := (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae first)).trans (measureReal_union_le _ _)
  have s := (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae second)).trans (measureReal_union_le _ _)
  change P.real L≤P.real survive+P.real (B∪E) at f
  change P.real survive≤P.real U+P.real (B∪E) at s
  have err : P.real (B∪E)≤error := measureReal_union_le _ _
  exact ⟨by change P.real L-error≤_; linarith only [f,err],s.trans (add_le_add_left err _)⟩

/-- Limit for a converging sequence of physical seed coordinates. The
hypotheses on the minimum and the safety radius are probability estimates
on one and the same sequence of laws. -/
theorem survival_from_scalar_limit {Ω : ℕ → Type*} [∀ n,MeasurableSpace (Ω n)] (P : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (P n)] (event : ∀ n,Set (Ω n)) (low height radius : ∀ n,Ω n → ℝ)
    (x : ℕ → ℝ) {a : ℝ} (conv : Tendsto x atTop (𝓝 a))
    (sign : ∀ᶠ n in atTop,∀ᵐ z ∂P n,(radius n z<low n z → z∈event n) ∧ (z∈event n → -radius n z≤low n z))
    (central : ∀ y,Tendsto (fun n => (P n).real {z | -y≤height n z}) atTop (𝓝 (standardCDF y)))
    (err : ∀ δ>0,Tendsto (fun n => (P n).real {z | δ≤|low n z-(x n+height n z)|}+
      (P n).real {z | δ≤radius n z}) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).real (event n)) atTop (𝓝 (standardCDF a)) := by
  let F n y := (P n).real {z | -y≤height n z}
  have mono n : Monotone (F n) := fun u v uv => measureReal_mono (fun _ h => (neg_le_neg uv).trans h)
  apply tendsto_order.mpr
  constructor
  · intro b below
    obtain ⟨r,rp,mod⟩ := Metric.continuousAt_iff.mp (show ContinuousAt standardCDF a from continuous_standardCDF.continuousAt)
      (standardCDF a-b) (sub_pos.mpr below)
    let δ := r/6
    have dp : 0<δ := by dsimp [δ]; positivity
    have dist : dist (a-3*δ) a<r := by rw [Real.dist_eq,show a-3*δ-a= -(3*δ) by ring,abs_neg,abs_of_nonneg (by positivity)]; dsimp [δ]; linarith
    have near := mod dist
    rw [Real.dist_eq,abs_lt] at near
    have bnd := (moving_gaussian_cut F mono central (conv.sub_const (3*δ))).sub (err δ dp)
    rw [sub_zero] at bnd
    filter_upwards [bnd.eventually (lt_mem_nhds (show b<standardCDF (a-3*δ) by linarith only [near.1])),sign] with n h s
    exact h.trans_le (finite_survival_sign_price (P n) (event n) (low n) (height n) (radius n) (x n) δ dp s).1
  · intro b above
    obtain ⟨r,rp,mod⟩ := Metric.continuousAt_iff.mp (show ContinuousAt standardCDF a from continuous_standardCDF.continuousAt)
      (b-standardCDF a) (sub_pos.mpr above)
    let δ := r/6
    have dp : 0<δ := by dsimp [δ]; positivity
    have dist : dist (a+3*δ) a<r := by rw [Real.dist_eq,add_sub_cancel_left,abs_of_nonneg (by positivity)]; dsimp [δ]; linarith
    have near := mod dist
    rw [Real.dist_eq,abs_lt] at near
    have bnd := (moving_gaussian_cut F mono central (conv.add_const (3*δ))).add (err δ dp)
    rw [add_zero] at bnd
    filter_upwards [bnd.eventually (gt_mem_nhds (show standardCDF (a+3*δ)<b by linarith only [near.2])),sign] with n h s
    exact (finite_survival_sign_price (P n) (event n) (low n) (height n) (radius n) (x n) δ dp s).2.trans_lt h

end GTAll.GaussianLimit
