import GTAll.QuenchedJoinedFieldSlices
import GTAll.QuenchedNumericalCompletedRows
import GTAll.MeasurableEnergy
namespace GTAll.Service
open Finset MeasureTheory GTAll.Energy GTAll.Path GTAll.Quenched GTAll.Revealment GTAll.Marks
open Classical
variable {V C Ω : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C] [MeasurableSpace Ω]

set_option maxHeartbeats 1250000
attribute [local irreducible] originalField physicalWord ordinaryMass

omit [Fintype V] [Fintype C] [DecidableEq C] in
private theorem delay_through_model (M : Model V C) (δ : V → ℝ) (t : ℝ) :
    through (withDelay M δ) t=withDelay (through M t) δ := rfl

omit [Fintype C] in
private theorem full_history_as_state (M : Model V C) (ord : List (C×V)) (b : Edges V) (t : ℝ) :
    fullHistory M ord b t=(fullState M ord b t).history := rfl

attribute [local irreducible] fullHistory fullState

/-- Transfer a bounded Borel comparison of the two actual fields from fixed
numerical durations to the original joint edge/clock law. Only original
edges and durations appear in the price of a rank or cap failure. -/
theorem physical_joint_field_observation (M : Model V C) (order : List (C×V))
    (d : V → Ω → ℝ) (md : ∀ i,Measurable (d i)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : ℝ) (u v : ℕ) {p : ℝ} (hp : 0<p) (p1 : p<1) (α c r : ℝ)
    (loss : ℝ×ℝ → ℝ) (lm : Measurable loss) (bounded : ∀ z,0≤loss z ∧ loss z≤4) :
    let I := randomEdges M.slow
    let J := PhysicalCell V M.serviceCap (Fintype.card V)
    let Q := cube (fun _ : ↥I => p) (fun _ => ⟨hp,p1⟩)
    let P := Measure.pi (fun _ : ↥I ⊕ J => coin p p1.le)
    let s := initial order ∅
    let z c := (members M c).card
    let b (x : Bits (↥I⊕J)) := liftFree I (fun e => x (.inl e))
    let A ω := through (withDelay M (fun i => d i ω)) τ
    let U x ω := wordColumns M (physicalWord (A ω) (b x) M.serviceCap (Fintype.card V) s (fun i => x (.inr i)))
    let Z x ω := (ordinaryMass z s.seen M.serviceCap (U x ω) (u+v):ℝ)-expectedMass M s.seen p (u+v)
    let bad := {y : Bits ↥I × Ω | let G := liftFree I y.1
      let h := (M.slow∩labels (fullHistory (A y.2) order G τ)).card
      crossesCaps (A y.2) order G τ ∨ h<u ∨ u+v<h}
    let Y x ω := loss (originalField (A ω) order (b x) τ p α,α*Z x ω)
    (∀ ω,(∫ x,Y x ω ∂P)≤c+r*P.real {x | ((fun i => x (.inl i)),ω)∈bad}) →
    (∫ y,Y y.1 y.2 ∂P.prod μ)≤c+r*(Q.prod μ).real bad := by
  intro I J Q P s z b A U Z bad Y fixed
  have zm x : Measurable (Z x) := numerical_completed_column_observation M d md order (b x) τ M.serviceCap
    (fun i => x (.inr i)) (fun cols => (ordinaryMass z s.seen M.serviceCap cols (u+v):ℝ)-expectedMass M s.seen p (u+v))
  have fx x : Measurable (fun ω => originalField (A ω) order (b x) τ p α) := by
    simp only [A,delay_through_model]
    exact measurable_field (through M τ) d md order (b x) τ p α
  have ym x : Measurable (Y x) := lm.comp ((fx x).prodMk ((zm x).const_mul α))
  let gate (used : Finset V) : ℝ := if M.massCap<used.card ∨ M.serviceCap≤(M.slow∩used).card ∨
    (M.slow∩used).card<u ∨ u+v<(M.slow∩used).card then 1 else 0
  let obs (y : Bits ↥I × Ω) := gate (labels (fullHistory (A y.2) order (liftFree I y.1) τ))
  have measSection (x : Bits ↥I) : Measurable (fun ω => obs (x,ω)) := by
    simp only [obs,A,delay_through_model,full_history_as_state]
    exact measurable_full_observation (through M τ) d md order (liftFree I x) τ (fun used _ _ => gate used)
  have obsm : Measurable obs :=
    (measurable_from_prod_countable (f:=fun y : Ω × Bits ↥I => obs (y.2,y.1)) measSection).comp measurable_swap
  have eq : bad=obs ⁻¹' {1} := by
    ext y
    simp only [bad,Set.mem_setOf_eq,Set.mem_preimage,Set.mem_singleton_iff,obs,gate,crossesCaps]
    change ((_ ∨ _) ∨ _ ∨ _) ↔ (if _ then (1:ℝ) else 0)=1
    simp only [show (A y.2).massCap=M.massCap from rfl,show (A y.2).serviceCap=M.serviceCap from rfl,
      show (A y.2).slow=M.slow from rfl,or_assoc]
    split_ifs <;> simp_all only [or_assoc,one_ne_zero,zero_ne_one,eq_self]
  exact joined_field_error_price (coin p p1.le) μ Y ym (fun x ω => bounded _) bad
    (by rw [eq]; exact obsm (measurableSet_singleton 1)) c r fixed
end GTAll.Service
