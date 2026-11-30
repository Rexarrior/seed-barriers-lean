import Mathlib.Probability.Kernel.Defs
import GTAll.ConditionalTerminalL2
namespace GTAll.ERCenter
open MeasureTheory ProbabilityTheory Set GTAll.Marks GTAll.Clocks
attribute [local instance] errorSeedSpace errorSeedDiscrete

/-- The private-seed law of an observable on shared data and exactly k
uniform seed vertices. Clocks inside the shared data may be continuous. -/
noncomputable def seedObservableKernel {W : Type*} [MeasurableSpace W] {n : ℕ}
    (k : Fin (n+1)) (F : W × Finset (Fin n) → ℝ) (mf : Measurable F) : Kernel W ℝ :=
  let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
  ⟨fun w => σ.map (fun S => F (w,S)),by
    apply Measure.measurable_of_measurable_coe
    intro A ma
    have eq (w : W) : σ.map (fun S => F (w,S)) A=σ (Prod.mk w ⁻¹' (F ⁻¹' A)) :=
      Measure.map_apply (mf.comp (measurable_const.prodMk measurable_id)) ma
    simp only [eq]
    exact measurable_measure_prodMk_left (mf ma)⟩

noncomputable instance seedObservableMarkov {W : Type*} [MeasurableSpace W] {n : ℕ} (k : Fin (n+1))
    (F : W × Finset (Fin n) → ℝ) (mf : Measurable F) : IsMarkovKernel (seedObservableKernel k F mf) :=
  ⟨fun _ => isProbabilityMeasure_map (mf.comp (measurable_const.prodMk measurable_id)).aemeasurable⟩

theorem seed_observable_event {W : Type*} [MeasurableSpace W] {n : ℕ}
    (k : Fin (n+1)) (F : W × Finset (Fin n) → ℝ) (mf : Measurable F) (w : W) {A : Set ℝ} (ma : MeasurableSet A) :
    ((seedObservableKernel k F mf) w).real A=
      (seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)).real
      (Prod.mk w ⁻¹' (F ⁻¹' A)) :=
  congrArg ENNReal.toReal (Measure.map_apply (μ:=seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt))
    (mf.comp (measurable_const.prodMk measurable_id)) ma)
end GTAll.ERCenter
