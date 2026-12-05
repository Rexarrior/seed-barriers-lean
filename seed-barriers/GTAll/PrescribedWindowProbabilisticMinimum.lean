import GTAll.PrescribedWindowLocalizedMinimum
import GTAll.AnnealedCDFContinuity

namespace GTAll.Prescribed
open Filter Topology Set MeasureTheory Real

/-- The full probability estimate for localization of a random continuum
minimum around its deterministic center. All three bad events live under
the same measure, even when the fields are dependent or the stop is random. -/
theorem continuum_minimum_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (I : Set ℝ) (A Y : ℝ → Ω → ℝ) (D : ℝ → ℝ) {x m H δ M e : ℝ}
    (mid : m∈I) (zero : D m=0) (hn : 0≤H) (dn : 0≤δ) (ep : 0<e) (cut : 2*M≤H*δ^2)
    (penalty : ∀ s∈I,H*(s-m)^2≤D s) :
    μ.real {z | e≤|sInf ((fun s => Y s z) '' I)-(x+A m z)|}≤
      μ.real {z | ∃ s∈I,M≤|A s z|}+
      μ.real {z | ∃ s∈I,|s-m|≤δ ∧ e/3≤|A s z-A m z|}+
      μ.real {z | ∃ s∈I,e/3≤|Y s z-(x+D s+A s z)|} := by
  let G := {z | ∃ s∈I,M≤|A s z|}
  let L := {z | ∃ s∈I,|s-m|≤δ ∧ e/3≤|A s z-A m z|}
  let R := {z | ∃ s∈I,e/3≤|Y s z-(x+D s+A s z)|}
  have incl : {z | e≤|sInf ((fun s => Y s z) '' I)-(x+A m z)|}⊆(G∪L)∪R := by
    intro z bad
    by_contra no
    have g : ∀ s∈I,|A s z|≤M := by
      intro s sm
      exact le_of_lt (lt_of_not_ge (fun h => no (Or.inl (Or.inl ⟨s,sm,h⟩))))
    have l : ∀ s∈I,|s-m|≤δ → |A s z-A m z|≤e/3 := by
      intro s sm dist
      exact le_of_lt (lt_of_not_ge (fun h => no (Or.inl (Or.inr ⟨s,sm,dist,h⟩))))
    have r : ∀ s∈I,|Y s z-(x+D s+A s z)|≤e/3 := by
      intro s sm
      exact le_of_lt (lt_of_not_ge (fun h => no (Or.inr ⟨s,sm,h⟩)))
    have locate := localized_gaussian_minimum (fun s => Y s z) (fun s => A s z) D mid zero dn hn
      (by positivity : 0≤e/3) cut penalty g l r
    change e≤|sInf ((fun s => Y s z) '' I)-(x+A m z)| at bad
    linarith only [locate,bad,ep]
  have joint := (measureReal_mono (μ:=μ) incl).trans (measureReal_union_le _ _)
  exact joint.trans (add_le_add_right (measureReal_union_le G L) _)

/-- With the exact neighborhood Λ^(-1/8) from the text the affordable
global noise level grows as Λ^(1/4)/32 in Gaussian units. -/
theorem shrinking_gaussian_penalty {Λ : ℕ → ℝ} (grow : Tendsto Λ atTop atTop) :
    let δ n := Λ n^(-(1/8:ℝ))
    let H n := sqrt (Λ n)/16
    let M n := Λ n^(1/4:ℝ)/32
    Tendsto δ atTop (𝓝 0) ∧ Tendsto M atTop atTop ∧ ∀ᶠ n in atTop,0≤δ n ∧ 2*M n=H n*(δ n)^2 := by
  intro δ H M
  have dp := grow.eventually_gt_atTop 0
  have dg := (tendsto_rpow_atTop (by norm_num : 0<(1/8:ℝ))).comp grow
  have di := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp dg
  have mg := (tendsto_rpow_atTop (by norm_num : 0<(1/4:ℝ))).comp grow
  refine ⟨di.congr' (dp.mono (fun n h => (rpow_neg h.le _).symm)),?_,?_⟩
  · change Tendsto (fun n => Λ n^(1/4:ℝ)/32) atTop atTop
    simpa only [div_eq_mul_inv,mul_comm (_:ℝ) (32:ℝ)⁻¹] using
      (tendsto_const_mul_atTop_of_pos (by norm_num : 0<(32:ℝ)⁻¹)).mpr mg
  · filter_upwards [dp] with n h
    have eq : Λ n^(1/4:ℝ)=sqrt (Λ n)*(δ n)^2 := by
      dsimp [δ]
      rw [sqrt_eq_rpow,←rpow_mul_natCast h.le,←rpow_add h]
      norm_num
    exact ⟨rpow_nonneg h.le _,by change 2*(Λ n^(1/4:ℝ)/32)=sqrt (Λ n)/16*(δ n)^2; rw [eq]; ring⟩

end GTAll.Prescribed
