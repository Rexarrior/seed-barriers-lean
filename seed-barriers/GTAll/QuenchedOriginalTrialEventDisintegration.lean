import GTAll.QuenchedSharedGraphDisintegration
import GTAll.ConditionalTerminalL2
namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.ERCenter GTAll.Clocks GTAll.Revealment
open Classical
attribute [local instance] errorSeedSpace errorSeedDiscrete
set_option maxHeartbeats 1600000

/-- Disintegrate an event on one original shared graph trial after taking
its symmetric difference. The statement also holds for arbitrary shared
clock laws and private exact-size seeds. -/
theorem original_one_trial_event_disintegration {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (k : Fin (n+1)) (ν : Measure ℕ) [IsProbabilityMeasure ν] (μ : Measure Bool) [IsProbabilityMeasure μ]
    (η : Measure Ω) [IsProbabilityMeasure η]
    (A : ∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → Bits ↥(randomEdges (univ.filter (fun v => 2≤r v))) → Ω → Finset (Fin n) → Prop)
    (am : ∀ r H b S,MeasurableSet {ω | A r H b ω S}) :
    let H (e : ReferenceInput n) := (graph e.2).induce {v | e.1 v=1}
    let D (r : Fin n → ℕ) := randomEdges (univ.filter (fun v => 2≤r v))
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
    let J := {y : (ReferenceInput n × Ω) × Finset (Fin n) |
      A y.1.1.1 (H y.1.1) (fun i => y.1.1.2 (.inl i.val)) y.1.2 y.2}
    ((P.prod η).prod σ).real J=
      ∫ ω,∫ e,(σ.prod (Measure.pi (fun _ : ↥(D e.1) => μ))).real
        {z | A e.1 (H e) z.2 ω z.1} ∂P ∂η := by
  intro H D P σ J
  let tag (r : Fin n → ℕ) (G : SimpleGraph (Ordinary r)) (b : Bits ↥(D r)) (ω : Ω) (S : Finset (Fin n)) : ℝ := if A r G b ω S then 1 else 0
  let T (y : (ReferenceInput n × Ω) × Finset (Fin n)) := tag y.1.1.1 (H y.1.1) (fun i => y.1.1.2 (.inl i.val)) y.1.2 y.2
  have tagM r H b S : Measurable (fun ω => tag r H b ω S) := Measurable.ite (am r H b S) measurable_const measurable_const
  have tm : Measurable T := by
    apply measurable_from_prod_countable
    intro S
    exact (measurable_from_prod_countable (f:=fun y : Ω × ReferenceInput n => T ((y.2,y.1),S))
      (fun e => tagM e.1 (H e) (fun i => e.2 (.inl i.val)) S)).comp measurable_swap
  have mt : MeasurableSet J := by
    have eq : J=T ⁻¹' {1} := by
      ext y
      simp only [J,T,tag,Set.mem_setOf_eq,Set.mem_preimage,Set.mem_singleton_iff]
      split_ifs with h
      · exact ⟨fun _ => rfl,fun _ => h⟩
      · exact ⟨fun a => (h a).elim,fun e => (zero_ne_one e).elim⟩
    exact eq ▸ tm (measurableSet_singleton 1)
  have ident : (∫ y,T y ∂(P.prod η).prod σ)=((P.prod η).prod σ).real J := integral_indicator_one mt
  have ti : Integrable T ((P.prod η).prod σ) := (integrable_const (1:ℝ)).mono' tm.aestronglyMeasurable
    (.of_forall (fun y => by dsimp only [T,tag]; split_ifs <;> norm_num))
  haveI : IsProbabilityMeasure σ := by dsimp only [σ]; infer_instance
  let F r G b (ω : Ω) := ∫ S,tag r G b ω S ∂σ
  have ff r G b ω : ‖F r G b ω‖≤1 := (norm_integral_le_integral_norm _).trans
    ((integral_mono Integrable.of_finite (integrable_const (1:ℝ)) (fun S => by dsimp only [tag]; split_ifs <;> norm_num)).trans_eq (by simp))
  rw [←ident,integral_prod _ ti]
  have mid := ti.integral_prod_left
  rw [integral_prod_symm _ mid]
  apply integral_congr_ae
  refine .of_forall (fun ω => ?_)
  have split := original_joint_shared_graph_integral ν μ 1 (fun r G b => F r G b ω) (fun r G b => ff r G b ω)
  refine Eq.trans split (integral_congr_ae (.of_forall (fun e => ?_)))
  let Q := Measure.pi (fun _ : ↥(D e.1) => μ)
  let set := {z : Finset (Fin n) × Bits ↥(D e.1) | A e.1 (H e) z.2 ω z.1}
  let U (y : Finset (Fin n) × Bits ↥(D e.1)) := tag e.1 (H e) y.2 ω y.1
  change (∫ b,∫ S,tag e.1 (H e) b ω S ∂σ ∂Q)=(σ.prod Q).real set
  exact (integral_prod_symm U Integrable.of_finite).symm.trans (integral_indicator_one (Set.to_countable set).measurableSet)
end GTAll.Service
