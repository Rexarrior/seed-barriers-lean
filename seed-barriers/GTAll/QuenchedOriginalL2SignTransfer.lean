import GTAll.ConditionalTerminalL2
namespace GTAll.ERCenter
open MeasureTheory Filter Set GTAll.Marks GTAll.Clocks
open scoped symmDiff
attribute [local instance] errorSeedSpace errorSeedDiscrete
set_option maxHeartbeats 1100000
attribute [local irreducible] seeds closure graph

private theorem square_probability_integrable {β : Type*} [MeasurableSpace β] {Q : Measure β} [IsProbabilityMeasure Q]
  {v : ℝ} (vr : v∈Icc 0 1) {g : β → ℝ} (mg : Measurable g) (gr : ∀ x,g x∈Icc 0 1) : Integrable (fun x => (g x-v)^2) Q := by
  apply (integrable_const (1:ℝ)).mono' ((mg.sub_const _).pow_const 2).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have a := (abs_le.mpr ⟨by linarith only [(gr x).1,vr.2],by linarith only [(gr x).2,vr.1]⟩ : |g x-v|≤1)
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) a 2

/-- Exact finite L² transfer for the original terminal event, allowing
arbitrary shared auxiliary clocks. The surrogate is evaluated on the very
same graph and seed, and its cost is the probability of unequal indicators. -/
theorem original_terminal_l2_sign_transfer {n : ℕ} (k : Fin (n+1)) (h : ℕ) {v : ℝ} (vr : v∈Icc 0 1)
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {Ω : Type*} [MeasurableSpace Ω] (η : Measure Ω) [IsProbabilityMeasure η]
    (J : Set ((((Fin n → ℕ) × (Address n (Fin n) → Bool)) × Ω) × Finset (Fin n))) (jm : MeasurableSet J) :
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
    let A (g : (Fin n → ℕ) × (Address n (Fin n) → Bool)) := {S | h≤(closure (graph g.2) g.1 S).card}
    let q g := conditionalTerminal k h (graph g.2) g.1
    let s z := σ.real (Prod.mk z ⁻¹' J)
    let D := {z | z.2∈A z.1.1} ∆ J
    (∫ g,(q g-v)^2 ∂P) ≤ (∫ z,(s z-v)^2 ∂P.prod η)+2*((P.prod η).prod σ).real D := by
  classical
  intro P σ A q s D
  letI : IsProbabilityMeasure P := Measure.prod.instIsProbabilityMeasure _ _
  letI : IsProbabilityMeasure σ := by dsimp only [σ]; infer_instance
  let E := (Fin n → ℕ) × (Address n (Fin n) → Bool)
  let C : Set (E × Finset (Fin n)) := {z | z.2∈A z.1}
  have am : MeasurableSet {z : (E × Ω) × Finset (Fin n) | z.2∈A z.1.1} :=
    C.to_countable.measurableSet.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have dm : MeasurableSet D := am.symmDiff jm
  let er (z : E × Ω) := σ.real (Prod.mk z ⁻¹' D)
  have meas {K : Set ((E × Ω) × Finset (Fin n))} (mk : MeasurableSet K) :
      Measurable (fun z => σ.real (Prod.mk z ⁻¹' K)) := (measurable_measure_prodMk_left (ν:=σ) mk).ennreal_toReal
  have sqI : Integrable (fun z => (s z-v)^2) (P.prod η) := by
    apply square_probability_integrable vr
    · exact meas jm
    · intro z
      exact ⟨measureReal_nonneg,measureReal_le_one⟩
  have irr : Integrable er (P.prod η) := (integrable_const (1:ℝ)).mono' (meas dm).aestronglyMeasurable
    (.of_forall fun _ => (Real.norm_of_nonneg measureReal_nonneg).le.trans measureReal_le_one)
  have iq : Integrable (fun g => (q g-v)^2) P := by
    apply square_probability_integrable vr
    · exact measurable_of_countable _
    · intro z
      exact ⟨measureReal_nonneg,measureReal_le_one⟩
  have est (z : E × Ω) : (q z.1-v)^2≤(s z-v)^2+2*er z := by
    have dist := abs_measureReal_sub_le_measureReal_symmDiff (μ:=σ) (s:=A z.1) (t:=Prod.mk z ⁻¹' J)
      (A z.1).to_countable.measurableSet.nullMeasurableSet (((measurable_const.prodMk measurable_id) jm).nullMeasurableSet)
    change |q z.1-s z|≤er z at dist
    have abs : |q z.1+s z-2*v|≤2 := abs_le.mpr ⟨by
      linarith only [(show 0≤q z.1 from measureReal_nonneg),(show 0≤s z from measureReal_nonneg),vr.2],by
      linarith only [(show q z.1≤1 from measureReal_le_one),(show s z≤1 from measureReal_le_one),vr.1]⟩
    have pay := mul_le_mul dist abs (abs_nonneg _) (show 0≤er z from measureReal_nonneg)
    rw [←abs_mul] at pay
    nlinarith only [(le_abs_self ((q z.1-s z)*(q z.1+s z-2*v))).trans pay]
  have changeLaw : (P.prod η).map Prod.fst=P := by simp
  have orig := integral_map (μ:=P.prod η) (f:=fun g => (q g-v)^2) measurable_fst.aemeasurable (measurable_of_countable _).aestronglyMeasurable
  rw [changeLaw] at orig
  have keep : MeasurePreserving Prod.fst (P.prod η) P := ⟨measurable_fst,changeLaw⟩
  have loss := integral_mono ((keep.integrable_comp iq.aestronglyMeasurable).mpr iq) (sqI.add (irr.const_mul 2)) est
  change (∫ z,(q z.1-v)^2 ∂P.prod η)≤∫ z,(s z-v)^2+2*er z ∂P.prod η at loss
  rw [←orig,integral_add sqI (irr.const_mul 2),integral_const_mul] at loss
  apply loss.trans_eq
  congr 2
  rw [measureReal_def,Measure.prod_apply dm,←integral_toReal]
  · rfl
  · exact (measurable_measure_prodMk_left dm).aemeasurable
  · exact .of_forall fun _ => measure_lt_top _ _
end GTAll.ERCenter
