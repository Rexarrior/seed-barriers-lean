import GTAll.QuenchedOriginalTrialEventDisintegration
import GTAll.QuenchedReconstructedGraph
import GTAll.QuenchedFiniteClosurePresentation
namespace GTAll.Service
open Set Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.ERCenter GTAll.Clocks GTAll.Revealment
open Classical
open scoped symmDiff
attribute [local instance] errorSeedSpace errorSeedDiscrete
attribute [local irreducible] graphFromObservation closure
set_option maxHeartbeats 1700000

/-- Equality for the symmetric difference with the actual, unmodified
terminal indicator. The original graph is reconstructed identically for
every seed on the single full-measure event of positive threshold labels. -/
theorem true_terminal_sign_disintegration {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (k : Fin (n+1)) (target : ℕ) (x : ℝ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (μ : Measure Bool) [IsProbabilityMeasure μ] (η : Measure Ω) [IsProbabilityMeasure η]
    (pos : ∀ᵐ j ∂ν,0<j)
    (F : ∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → Bits ↥(randomEdges (univ.filter (fun i => 2≤r i))) → Ω → Finset (Fin n) → ℝ)
    (fm : ∀ r H b S,Measurable (fun ω => F r H b ω S)) :
    let H (e : ReferenceInput n) := (graph e.2).induce {v | e.1 v=1}
    let D (r : Fin n → ℕ) := randomEdges (univ.filter (fun v => 2≤r v))
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
    let U := (ReferenceInput n × Ω) × Finset (Fin n)
    let hit := {z : U | target≤(closure (graph z.1.1.2) z.1.1.1 z.2).card}
    let sign := {z : U | -x<F z.1.1.1 (H z.1.1) (fun i => z.1.1.2 (.inl i.val)) z.1.2 z.2}
    let loss (e : ReferenceInput n) (ω : Ω) := (σ.prod (Measure.pi (fun _ : ↥(D e.1) => μ))).real
      ({y | target≤(closure (graphFromObservation e.1 (H e) y.2) e.1 y.1).card} ∆
       {y | -x<F e.1 (H e) y.2 ω y.1})
    ((P.prod η).prod σ).real (hit ∆ sign)=∫ ω,∫ e,loss e ω ∂P ∂η := by
  intro H D P σ U hit sign loss
  haveI : IsProbabilityMeasure σ := by dsimp only [σ]; infer_instance
  let T (r : Fin n → ℕ) (G : SimpleGraph (Ordinary r)) (b : Bits ↥(D r)) (S : Finset (Fin n)) :=
    target≤(closure (graphFromObservation r G b) r S).card
  let A r G b (ω : Ω) S := (T r G b S ∧ ¬ -x<F r G b ω S) ∨ (-x<F r G b ω S ∧ ¬T r G b S)
  have am r G b S : MeasurableSet {ω | A r G b ω S} := by
    have h : MeasurableSet {ω | -x<F r G b ω S} := measurableSet_lt measurable_const (fm r G b S)
    by_cases ht : T r G b S
    · simpa only [A,ht,true_and,not_true_eq_false,and_false,or_false] using h.compl
    · simpa only [A,ht,false_and,not_false_eq_true,and_true,false_or] using h
  have dis := original_one_trial_event_disintegration k ν μ η A am
  have support : ∀ᵐ r ∂Measure.pi (fun _ : Fin n => ν),∀ i,0<r i :=
    ae_all_iff.mpr fun i => (coordinate_law (fun _ : Fin n => ν) i).quasiMeasurePreserving.ae pos
  have epos : ∀ᵐ e ∂P,∀ i,0<e.1 i := Measure.quasiMeasurePreserving_fst.ae support
  have cpos : ∀ᵐ t ∂P.prod η,∀ i,0<t.1.1 i := Measure.quasiMeasurePreserving_fst.ae epos
  have spos : ∀ᵐ z ∂(P.prod η).prod σ,∀ i,0<z.1.1.1 i := Measure.quasiMeasurePreserving_fst.ae cpos
  refine Eq.trans (measureReal_congr ?_) dis
  filter_upwards [spos] with z zp
  have eq := graphFromObservation_original z.1.1.1 zp z.1.1.2
  apply propext
  change ((_ ∧ ¬_) ∨ (_ ∧ ¬_)) ↔ A _ _ _ _ _
  dsimp only [A,T]
  rw [eq]
  simp only [hit,sign,H,Set.mem_setOf_eq,fin_closure_canonical]
  rfl
end GTAll.Service
