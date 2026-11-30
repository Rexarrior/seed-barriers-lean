import GTAll.PhysicalOriginalNaturalQuadratic
import GTAll.PhysicalPredictableVersion
namespace GTAll.Clocks
open MeasureTheory Finset GTAll.Pairing GTAll.ClockQueue
noncomputable def pastPredictableReal {Ω : Type*} (B : NNReal → Ω → ℝ) (t : NNReal) (w : Ω) :=
  (pastSup B (t,w)).toReal

theorem past_predictable_section_adapted {Ω : Type*} [m : MeasurableSpace Ω]
    (f : Filtration NNReal m) (B : NNReal → Ω → ℝ) (ad : Adapted f B) :
    Adapted f (pastPredictableReal B) := by
  intro t
  apply Measurable.stronglyMeasurable
  apply ENNReal.measurable_toReal.comp
  letI := f t
  apply Measurable.iSup
  intro q
  by_cases early : (q:ℝ).toNNReal<t
  · simp only [early,if_true]
    exact ENNReal.measurable_ofReal.comp (((ad _).mono (f.mono early.le)).measurable)
  · simp only [early,if_false];exact measurable_const

theorem martingale_adapted_indistinguishable {I Ω : Type*} [Preorder I] [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Filtration I m) {X Y : I → Ω → ℝ}
    (mart : Martingale X f P) (ad : Adapted f Y) (eq : ∀ᵐ w ∂P,∀ t,Y t w=X t w) : Martingale Y f P := by
  refine ⟨ad,?_⟩
  intro s t st
  exact (condExp_congr_ae (eq.mono fun w hw => hw t)).trans ((mart.2 s t st).trans (eq.mono fun w hw => (hw s).symm))

theorem original_predictable_weighted_bracket {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) [Nonempty (Fin (endCount (k+1)))] (owner : Fin (endCount (k+1)) → V) (R : V → ℕ) (seed : Finset V)
    {g F G : ℝ → ℝ} (cg : Continuous g) (df : ∀ x,HasDerivAt F (g x) x) (dg : ∀ x,HasDerivAt G ((g x)^2) x) :
    let n := k+1
    let P := clockProduct (endCount n)
    let f := markedRingFiltration owner R seed n
    ∃ M B : NNReal → (Fin (endCount n) → ℝ) → ℝ,Martingale M f P ∧
      Martingale (fun t w => (M t w)^2-B t w) f P ∧
      Measurable[physicalPredictableSpace f] (fun p : NNReal × (Fin (endCount n) → ℝ) => B p.1 p.2) ∧
      Adapted f B ∧
      ∀ᵐ w ∂P,(∀ t,M t w=actualJumpPay owner R seed n g t w-actualExposure owner R seed n g t w ∧
          B t w=actualExposure owner R seed n (fun x => (g x)^2) t w) ∧
        B 0 w=0 ∧ Continuous (fun t => B t w) ∧ Monotone (fun t => B t w) := by
  intro n P f
  obtain ⟨M,B,mm,square,ad,paths⟩ := original_physical_natural_quadratic k owner R seed cg df dg
  let C := pastPredictableReal B
  have indist : ∀ᵐ w ∂P,∀ t,C t w=B t w := paths.mono fun w hw t =>
    past_sup_recovers_continuous B w hw.2.1 hw.2.2.1 hw.2.2.2 t
  have ac : Adapted f C := past_predictable_section_adapted f B ad
  refine ⟨M,C,mm,martingale_adapted_indistinguishable P f square (fun t => ((mm.adapted t).pow 2).sub (ac t))
    (indist.mono (fun w hw t => by simp only [hw t])),ENNReal.measurable_toReal.comp (past_sup_predictable f ad),ac,?_⟩
  filter_upwards [indist,paths] with w hw hp
  have eq : (fun t => C t w)=(fun t => B t w) := funext hw
  refine ⟨fun t => ⟨(hp.1 t).1,(hw t).trans (hp.1 t).2⟩,(hw 0).trans hp.2.1,?_,?_⟩
  · rw [eq];exact hp.2.2.1
  · rw [eq];exact hp.2.2.2
end GTAll.Clocks
