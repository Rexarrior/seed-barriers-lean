import GTAll.QuenchedJointFieldObservation
import GTAll.QuenchedStoppedFieldPrice
import GTAll.QuenchedNumericalCompletedRows
import GTAll.MeasurableEnergy
namespace GTAll.Service
open Finset MeasureTheory GTAll.Energy GTAll.Path GTAll.Quenched GTAll.Revealment GTAll.Marks
open Classical
variable {V C Ω : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C] [MeasurableSpace Ω]

/-- At fixed observed graph and seed identities, the true physical phase and
the reference field have the stated squared-error price under the original
joint Bernoulli edge and delay law with independent reference fillers. -/
theorem original_joint_bridge_price (M : Model V C) (g : Geometry M) (pos : ∀ i∈M.slow,0<M.threshold i)
    (order : List (C×V)) (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (scan : ∀ i,i∈M.scan) (d : V → Ω → ℝ) (md : ∀ i,Measurable (d i)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : ℝ) (u v : ℕ) (room : u+v≤M.serviceCap) {p D : ℝ} (hp : 0<p) (p1 : p<1)
    (size : ∀ c,((members M c).card:ℝ)≤D) (inv : ∀ c,(survivalFactor p (members M c).card (u+v))⁻¹≤2)
    (t w α : ℝ) :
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
    (∫ y,‖unitPhase t w (originalField (A y.2) order (b y.1) τ p α)-unitPhase t w (α*Z y.1 y.2)‖^2 ∂P.prod μ)≤
      2*(t*α/w)^2*(32*p*v*(∑ c,(z c:ℝ)^3)+(2*((u+v:ℕ):ℝ)*p*D)^2*(((u+v:ℕ):ℝ)*p)*(∑ c,(z c:ℝ)^3))+
        4*(Q.prod μ).real bad := by
  intro I J Q P s z b A U Z bad
  let loss (r : ℝ×ℝ) := ‖unitPhase t w r.1-unitPhase t w r.2‖^2
  have lm : Measurable loss := by unfold loss unitPhase; fun_prop
  have bounds r : 0≤loss r ∧ loss r≤4 :=
    ⟨sq_nonneg _,(pow_le_pow_left₀ (norm_nonneg _) (phase_distance_cap t w _ _) 2).trans_eq (by norm_num)⟩
  apply physical_joint_field_observation M order d md μ τ u v hp p1 α _ 4 loss lm bounds
  intro ω
  have geo : Geometry (A ω) := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  exact original_stopped_field_price (A ω) geo pos order uniq fixed scan τ rfl u v room hp p1 size inv t w α
end GTAll.Service
