import GTAll.QuenchedJointFieldObservation
import GTAll.QuenchedStoppedFieldTail
import GTAll.QuenchedNumericalCompletedRows
import GTAll.MeasurableEnergy
namespace GTAll.Service
open Finset MeasureTheory GTAll.Energy GTAll.Path GTAll.Quenched GTAll.Revealment GTAll.Marks
open Classical
variable {V C Ω : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C] [MeasurableSpace Ω]

set_option maxHeartbeats 1500000
attribute [local irreducible] physicalWord originalField fullHistory ordinaryMass

/-- Actual joint scalar comparison. The conditional error from the reference
is paid once by the full original deadline failure. -/
theorem original_joint_scalar_tail (M : Model V C) (g : Geometry M) (pos : ∀ i∈M.slow,0<M.threshold i)
    (order : List (C×V)) (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (scan : ∀ i,i∈M.scan) (d : V → Ω → ℝ) (md : ∀ i,Measurable (d i)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : ℝ) (u v : ℕ) (room : u+v≤M.serviceCap) {p D : ℝ} (hp : 0<p) (p1 : p<1)
    (size : ∀ c,((members M c).card:ℝ)≤D) (inv : ∀ c,(survivalFactor p (members M c).card (u+v))⁻¹≤2)
    (w α a₀ : ℝ) (ap : 0<a₀) :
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
    (P.prod μ).real {y | a₀≤|(originalField (A y.2) order (b y.1) τ p α-α*Z y.1 y.2)/w|}≤
      (2*(α/w)^2*(32*p*v*(∑ c,(z c:ℝ)^3)+(2*((u+v:ℕ):ℝ)*p*D)^2*(((u+v:ℕ):ℝ)*p)*(∑ c,(z c:ℝ)^3)))/a₀^2+
        (Q.prod μ).real bad := by
  intro I J Q P s z b A U Z bad
  let large := {r : ℝ×ℝ | a₀≤|(r.1-r.2)/w|}
  let loss := large.indicator (fun _ => (1:ℝ))
  have ml : MeasurableSet large := measurableSet_le measurable_const ((measurable_fst.sub measurable_snd).div_const w).abs
  have bounds r : 0≤loss r ∧ loss r≤4 := by by_cases m : r∈large <;> simp [loss,m]
  have zm x : Measurable (Z x) := numerical_completed_column_observation M d md order (b x) τ M.serviceCap
    (fun i => x (.inr i)) (fun cols => (ordinaryMass z s.seen M.serviceCap cols (u+v):ℝ)-expectedMass M s.seen p (u+v))
  let fields (y : Bits (↥I⊕J) × Ω) := (originalField (A y.2) order (b y.1) τ p α,α*Z y.1 y.2)
  have fm : Measurable fields := (measurable_from_prod_countable (f:=fun y : Ω × Bits (↥I⊕J) => fields (y.2,y.1))
    (fun x => (measurable_field (through M τ) d md order (b x) τ p α).prodMk ((zm x).const_mul α))).comp measurable_swap
  have joint : (∫ y,loss (fields y) ∂P.prod μ)=(P.prod μ).real (fields ⁻¹' large) := by
    exact integral_indicator_one (ml.preimage fm)
  change (P.prod μ).real (fields ⁻¹' large)≤_
  rw [←joint]
  rw [←one_mul ((Q.prod μ).real bad)]
  apply physical_joint_field_observation M order d md μ τ u v hp p1 α _ 1 loss (measurable_const.indicator ml) bounds
  intro ω
  let f (x : Bits (↥I⊕J)) := fields (x,ω)
  have actual : (∫ x,loss (f x) ∂P)=P.real (f ⁻¹' large) := integral_indicator_one (Set.to_countable _).measurableSet
  change (∫ x,loss (f x) ∂P)≤_
  rw [actual,one_mul]
  have geo : Geometry (A ω) := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  exact original_stopped_field_tail (A ω) geo pos order uniq fixed scan τ rfl u v room hp p1 size inv w α a₀ ap
end GTAll.Service
