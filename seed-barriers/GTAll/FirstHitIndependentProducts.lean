import GTAll.FirstHitIndependentRows
namespace GTAll.Clocks
open MeasureTheory Set Finset Filter
open Classical

/-- On every past event of the joint row filtration one chosen coordinate can
be advanced through its martingale, even with an arbitrary frozen factor
depending on all *other* coordinates at later dates. -/
theorem independent_coordinate_integral_replacement {n : ℕ} {Ω : Fin (n+1) → Type*} [m : ∀ i,MeasurableSpace (Ω i)]
    (μ : ∀ i,Measure (Ω i)) [∀ i,IsProbabilityMeasure (μ i)] (f : ∀ i,Filtration NNReal (m i))
    (i : Fin (n+1)) (X : NNReal → Ω i → ℝ) (mart : Martingale X (f i) (μ i))
    (Y : (∀ i,Ω i) → ℝ) (fixed : ∀ x y,(∀ k,k≠i → x k=y k) → Y x=Y y)
    {s t : NNReal} (st : s≤t) (E : Set (∀ i,Ω i)) (past : MeasurableSet[simultaneousRowFiltration f s] E)
    (is₁ : Integrable (fun w => Y w*X s (w i)) (Measure.pi μ))
    (is₂ : Integrable (fun w => Y w*X t (w i)) (Measure.pi μ)) :
    (∫ w in E,Y w*X s (w i) ∂Measure.pi μ)=∫ w in E,Y w*X t (w i) ∂Measure.pi μ := by
  let P := Measure.pi μ
  let Q := Measure.pi fun j : Fin n => μ (i.succAbove j)
  let e := (MeasurableEquiv.piFinSuccAbove Ω i).trans MeasurableEquiv.prodComm
  have law : MeasurePreserving e P (Q.prod (μ i)) := Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove μ i)
  let B := e.symm ⁻¹' E
  have bm : MeasurableSet B := e.symm.measurable ((simultaneousRowFiltration f).le s E past)
  let pay := fun (u : NNReal) (p : ((j : Fin n) → Ω (i.succAbove j)) × Ω i) => Y (e.symm p)*X u p.2
  have repr (u w) : pay u (e w)=Y w*X u (w i) := by dsimp only [pay];rw [e.symm_apply_apply];rfl
  have lifted (u) (ok : Integrable (fun w => Y w*X u (w i)) P) : Integrable (pay u) (Q.prod (μ i)) := by
    apply (law.integrable_comp_emb e.measurableEmbedding).mp
    simpa only [Function.comp_def,repr] using ok
  have step (u) : (∫ w in E,Y w*X u (w i) ∂P)=(∫ p in B,pay u p ∂Q.prod (μ i)) := by
    have pre : e ⁻¹' B=E := by ext w;simp [B]
    rw [←law.setIntegral_preimage_emb e.measurableEmbedding,pre];simp only [repr]
  rw [step,step,←integral_indicator bm,←integral_indicator bm,
    integral_prod _ ((lifted s is₁).indicator bm),integral_prod _ ((lifted t is₂).indicator bm)]
  apply integral_congr_ae
  filter_upwards with y
  let C := Prod.mk y ⁻¹' B
  have cm : MeasurableSet C := bm.preimage measurable_prodMk_left
  have cmPast : MeasurableSet[f i s] C := by
    letI : ∀ j,MeasurableSpace (Ω j) := fun j => f j s
    exact (((MeasurableEquiv.piFinSuccAbove Ω i).trans MeasurableEquiv.prodComm).symm.measurable.comp measurable_prodMk_left) past
  obtain ⟨x₀,_⟩ := (show ∀ᵐ _x ∂μ i,True from .of_forall fun _ => trivial).exists
  let c := Y (e.symm (y,x₀))
  have same (x) : Y (e.symm (y,x))=c := by
    apply fixed
    intro k ne
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq ne
    change i.insertNth x y (i.succAbove a)=i.insertNth x₀ y (i.succAbove a)
    simp
  have sec (u) : (∫ x,B.indicator (pay u) (y,x) ∂μ i)=c*(∫ x in C,X u x ∂μ i) := by
    rw [←integral_const_mul,←integral_indicator cm]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hit : (y,x)∈B
    · simp [Set.indicator_apply,C,hit,pay,same]
    · simp [Set.indicator_apply,C,hit]
  exact (sec s).trans ((congrArg (c*·) (mart.setIntegral_eq st cmPast)).trans (sec t).symm)

theorem cross_row_martingale {n : ℕ} {Ω : Fin (n+1) → Type*} [m : ∀ i,MeasurableSpace (Ω i)]
    (μ : ∀ i,Measure (Ω i)) [∀ i,IsProbabilityMeasure (μ i)] (f : ∀ i,Filtration NNReal (m i))
    {i k : Fin (n+1)} (ne : i≠k) (X : NNReal → Ω i → ℝ) (Y : NNReal → Ω k → ℝ)
    (mx : Martingale X (f i) (μ i)) (my : Martingale Y (f k) (μ k))
    (ints : ∀ t u,Integrable (fun w => X t (w i)*Y u (w k)) (Measure.pi μ)) :
    Martingale (fun t w => X t (w i)*Y t (w k)) (simultaneousRowFiltration f) (Measure.pi μ) := by
  let F := simultaneousRowFiltration f
  have ad : Adapted F (fun t w => X t (w i)*Y t (w k)) :=
    fun t => ((lift_independent_row_martingale μ f i X mx).adapted t).mul ((lift_independent_row_martingale μ f k Y my).adapted t)
  refine ⟨ad,?_⟩
  intro s t st
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (ints t t) (fun _ _ _ => (ints s s).integrableOn) _ (ad s).aestronglyMeasurable
  intro E past _
  have one := independent_coordinate_integral_replacement μ f k Y my (fun w => X s (w i))
    (fun _ _ eq => congrArg _ (eq i ne)) st E past (ints s s) (ints s t)
  have two := independent_coordinate_integral_replacement μ f i X mx (fun w => Y t (w k))
    (fun _ _ eq => congrArg _ (eq k ne.symm)) st E past (by simpa only [mul_comm] using ints s t) (by simpa only [mul_comm] using ints t t)
  simpa only [mul_comm] using (one.trans (by simpa only [mul_comm] using two))
end GTAll.Clocks
