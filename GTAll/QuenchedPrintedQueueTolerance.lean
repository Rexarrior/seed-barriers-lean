import GTAll.QuenchedPrintedQueueResidual
import GTAll.QuenchedAdaptiveQueueTolerance
import GTAll.QueueCutoffAdmission
namespace GTAll.Service
open Finset Set Filter Topology Real MeasureTheory GTAll.ERCenter GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Path
open GTAll.Revealment GTAll.Rows
open Classical
attribute [local instance 2000] queueEnvFinEq
attribute [local instance] originalQueueEnvSpace originalQueueEnvDiscrete
attribute [local irreducible] frozenQueueStatistic earlyGraphSupremum
set_option maxHeartbeats 1200000

/-- At the deterministic printed budget, the relative tolerance and its one-trial queue exceedance probability vanish in the observation law. -/
theorem printed_queue_tail_at_vanishing_tolerance {d : ℕ → ℝ} (c qmin L B κ x : ℝ)
    (cp : 0<c) (qp : 0<qmin) (kp : 0<κ) (kq : κ<qmin)
    (large : 1+16*c/qmin<L/2) (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (reach : 8*c*(L+1)≤B) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ qmin≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (o : ∀ n,∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),EarlyServiceOrders r H) :
    let P := referenceEnvironmentLaw ν μ
    let q n := (ν n).real {2}
    let w (n : ℕ) := sqrt (n/(q n*(d n)^3))
    let g n := thresholdCDF (ν n)
    let center (n : ℕ) := height n (d n/n) (g n) (firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n)))
    let k n (_r : Fin n → ℕ) (_H : SimpleGraph (Ordinary _r)) := min ⌊center n+x*w n⌋₊ n
    let H (i : EnvironmentPoint) := (graph i.2.2).induce {v | i.2.1 v=1}
    let X (i : EnvironmentPoint) := if hp : d i.1/i.1<1 then
      frozenQueueStatistic i.2.1 (H i) (o i.1 i.2.1 (H i)) ⌊B*i.1/(d i.1)^4⌋₊ (k i.1 i.2.1 (H i)) (min_le_right _ _) (w i.1) (d i.1/i.1) hp else 0
    let u (i : EnvironmentPoint) := max (sqrt (X i)) (1/d i.1)
    let tail (i : EnvironmentPoint) := if hp : d i.1/i.1<1 then
      let f := ⌊B*i.1/(d i.1)^4⌋₊
      let r := i.2.1
      let O := o i.1 r (H i)
      let a := k i.1 r (H i)
      let D := randomEdges (univ.filter (fun v => 2≤r v))
      let I := PhysicalCell (Fin i.1) f (Fintype.card (Fin i.1))
      let law := Measure.pi (fun _ : ↥D ⊕ I => coin (d i.1/i.1) hp.le)
      let σ := seeds (V:=Fin i.1) a (by simpa only [Fintype.card_fin] using min_le_right _ i.1)
      (σ.prod law).real {z | u i*w i.1<earlyGraphSupremum r (H i) z.1 O.delays O.initialOrder O.outsideScan O.componentOrder f a (d i.1/i.1) z.2}
      else 0
    Tendsto u (environmentFilter P) (𝓝 0) ∧ Tendsto tail (environmentFilter P) (𝓝 0) := by
  intro P q w g center k H X u tail
  have idx := environment_index_tendsto P
  have rate := printed_frozen_queue_residual_vanishes c qmin L B κ x cp qp kp kq large Bp largeB reach pos lower upper ν μ atoms edge o
  have root : Tendsto (fun i => sqrt (X i)) (environmentFilter P) (𝓝 0) := by
    simpa only [sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp rate
  have inv := tendsto_inv_atTop_zero.comp ((component_window_rates pos lower upper).1.comp idx)
  refine ⟨by simpa only [u,one_div,max_self] using root.max inv,?_⟩
  apply squeeze_zero' _ _ root
  · apply Eventually.of_forall
    intro i
    dsimp only [tail]
    split
    · exact measureReal_nonneg
    · exact le_rfl
  · filter_upwards [idx.eventually (rounded_early_cutoff (le_refl (0:ℝ)) pos lower upper),idx.eventually atoms]
      with i range atms
    have dp := zero_lt_one.trans_le range.2.1
    have np : 0<(i.1:ℝ) := by exact_mod_cast range.1
    have qpos : 0<q i.1 := qp.trans_le atms.2.2
    have wp : 0<w i.1 := sqrt_pos.mpr (div_pos np (mul_pos qpos (pow_pos dp 3)))
    simp only [tail,u,X,dif_pos range.2.2.1]
    exact original_queue_tail_at_frozen_tolerance i.2.1 (H i) (o i.1 i.2.1 (H i)) _ _ (min_le_right _ _)
      wp range.2.2.1 (one_div_pos.mpr dp) ((div_le_one dp).mpr range.2.1)
end GTAll.Service
