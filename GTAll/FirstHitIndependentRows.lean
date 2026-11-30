import GTAll.FirstHitOriginalMartingale
import GTAll.PrescribedWindowOrdinarySupremum
namespace GTAll.Clocks
open MeasureTheory ProbabilityTheory Set Finset Filter
open Classical

def simultaneousRowFiltration {ι : Type*} {Ω : ι → Type*} [m : ∀ i,MeasurableSpace (Ω i)]
    (f : ∀ i,Filtration NNReal (m i)) : Filtration NNReal (MeasurableSpace.pi : MeasurableSpace (∀ i,Ω i)) where
  seq t := @MeasurableSpace.pi _ Ω (fun i => f i t)
  mono' _ _ h := iSup_mono fun i => MeasurableSpace.comap_mono ((f i).mono h)
  le' t := iSup_mono fun i => MeasurableSpace.comap_mono ((f i).le t)

/-- Adding other independent rows' observed histories preserves the actual
conditional-expectation equation. Events in the joint past may depend on
every observed row. -/
theorem lift_independent_row_martingale {n : ℕ} {Ω : Fin (n+1) → Type*} [m : ∀ i,MeasurableSpace (Ω i)]
    (μ : ∀ i,Measure (Ω i)) [∀ i,IsProbabilityMeasure (μ i)] (f : ∀ i,Filtration NNReal (m i))
    (i : Fin (n+1)) (X : NNReal → Ω i → ℝ) (mart : Martingale X (f i) (μ i)) :
    Martingale (fun t w => X t (w i)) (simultaneousRowFiltration f) (Measure.pi μ) := by
  let P := Measure.pi μ
  let Q := Measure.pi fun j : Fin n => μ (i.succAbove j)
  let e := (MeasurableEquiv.piFinSuccAbove Ω i).trans MeasurableEquiv.prodComm
  have law : MeasurePreserving e P (Q.prod (μ i)) :=
    Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove μ i)
  have ad : Adapted (simultaneousRowFiltration f) (fun t (w : ∀ i,Ω i) => X t (w i)) := by
    intro t
    exact (mart.adapted t).comp_measurable (@measurable_pi_apply _ Ω (fun i => f i t) i)
  have int (t) : Integrable (fun w : ∀ i,Ω i => X t (w i)) P :=
    ((coordinate_law μ i).integrable_comp (mart.integrable t).aestronglyMeasurable).mpr (mart.integrable t)
  refine ⟨ad,?_⟩
  intro s t st
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq ((simultaneousRowFiltration f).le s) (int t)
    (fun _ _ _ => (int s).integrableOn) _ (ad s).aestronglyMeasurable
  intro A past _
  let B := e.symm ⁻¹' A
  have bm : MeasurableSet B := e.symm.measurable ((simultaneousRowFiltration f).le s A past)
  have step (u : NNReal) : (∫ w in A,X u (w i) ∂P)=(∫ p in B,X u p.2 ∂Q.prod (μ i)) := by
    have pre : e ⁻¹' B=A := by ext w;simp [B]
    rw [←law.setIntegral_preimage_emb e.measurableEmbedding,pre];rfl
  have lifted (u) : Integrable (fun p : ((j : Fin n) → Ω (i.succAbove j)) × Ω i => X u p.2) (Q.prod (μ i)) :=
    (law.integrable_comp_emb e.measurableEmbedding).mp (int u)
  rw [step,step,←integral_indicator bm,←integral_indicator bm,
    integral_prod _ ((lifted s).indicator bm),
    integral_prod _ ((lifted t).indicator bm)]
  apply integral_congr_ae
  filter_upwards with y
  let C := Prod.mk y ⁻¹' B
  have cm : MeasurableSet C := bm.preimage measurable_prodMk_left
  have cmPast : MeasurableSet[f i s] C := by
    letI : ∀ j,MeasurableSpace (Ω j) := fun j => f j s
    have back := ((MeasurableEquiv.piFinSuccAbove Ω i).trans MeasurableEquiv.prodComm).symm.measurable
    exact (back.comp measurable_prodMk_left) past
  have sec (u : NNReal) : (∫ x,B.indicator (fun p => X u p.2) (y,x) ∂μ i)=(∫ x in C,X u x ∂μ i) := by
    rw [←integral_indicator cm];congr 1
  exact (sec s).trans ((mart.setIntegral_eq st cmPast).trans (sec t).symm)

theorem original_nonseed_first_hit_martingales {n : ℕ} (j : Fin (n+1) → ℕ) (seed : Finset (Fin (n+1)))
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (weight : Fin (n+1) → ℝ) :
    let q := ν.real {1}
    let P := Measure.pi fun i => clockRowLaw (j i) ν
    let f := fun i => if i∈seed then ⊥ else rowHitFiltration (j i)
    let Z := fun i (t : NNReal) (w : ∀ i,(Fin (j i) → ℝ) × ℕ) =>
      if i∈seed then 0 else rowHitCount (j i) t (w i)-firstRowExposure (j i) q t (w i)
    iIndepFun (fun i w t => Z i t w) P ∧
      (∀ i,Martingale (Z i) (simultaneousRowFiltration f) P) ∧
      Martingale (fun t w => ∑ i,weight i*Z i t w) (simultaneousRowFiltration f) P := by
  intro q P f Z
  let Y := fun i (z : (Fin (j i) → ℝ) × ℕ) (t : NNReal) =>
    if i∈seed then 0 else rowHitCount (j i) t z-firstRowExposure (j i) q t z
  have each i : Martingale (fun t z => Y i z t) (f i) (clockRowLaw (j i) ν) := by
    by_cases yes : i∈seed
    · simpa [Y,f,yes] using (martingale_zero ℝ (⊥ : Filtration NNReal _) (clockRowLaw (j i) ν))
    · simpa [Y,f,yes,q] using actual_row_hit_martingale (j i) ν
  have ym i : Measurable (Y i) := measurable_pi_lambda _ fun t =>
    (((each i).adapted t).mono ((f i).le t)).measurable
  have proj i := coordinate_law (fun i => clockRowLaw (j i) ν) i
  have ind : iIndepFun (fun i : Fin (n+1) => Function.eval i) P := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (proj i).aemeasurable)).mpr
    simp only [fun i => (proj i).map_eq];exact Measure.map_id
  have all i : Martingale (Z i) (simultaneousRowFiltration f) P :=
    lift_independent_row_martingale (fun i => clockRowLaw (j i) ν) f i _ (each i)
  refine ⟨ind.comp Y ym,all,?_⟩
  generalize (univ : Finset (Fin (n+1)))=S
  induction S using Finset.induction_on with
  | empty => simpa using martingale_zero ℝ (simultaneousRowFiltration f) P
  | @insert i S hi ih =>
    simpa only [sum_insert hi,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using ((all i).smul (weight i)).add ih
end GTAll.Clocks
