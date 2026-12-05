import GTAll.QuenchedNormalizedIncrementCost
import GTAll.QuenchedColumnMaximal
import GTAll.ReferenceOriginalAnchoredModulus
namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Revealment GTAll.Path GTAll.Energy
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- Uniform fixed-delay L² modulus of the normalized field on the
original completed graph rows over the entire service strip. The
anchor is its right endpoint, as in the deadline argument. -/
theorem original_normalized_strip_deviation (M : Model V C) (g : Geometry M)
    (pos : ∀ v∈M.slow,0<M.threshold v) (order : List (C×V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (f u v : ℕ) (room : u+v≤f) {p : ℝ} (hp : 0<p) (p1 : p<1)
    (bound : ∀ c,(survivalFactor p (members M c).card (u+v))⁻¹≤2) :
    let D := randomEdges M.slow
    let I := PhysicalCell V f (Fintype.card V)
    let P := Measure.pi (fun _ : ↥D ⊕ I => coin p p1.le)
    let s := initial order ∅
    let z c := (members M c).card
    let a c := if c∈s.seen then 0 else (z c:ℝ)
    let U (x : (↥D ⊕ I) → Bool) := wordColumns M (physicalWord M (liftFree D (fun e => x (.inl e))) f
      (Fintype.card V) s (fun i => x (.inr i)))
    let field x h := ∑ c,a c*normalizedEntry p (z c) h (if columnTime f (z c) (U x c)≤h then 1 else 0)
    (∫ x,(running (fun j => field x (u+j)-field x (u+v)) v)^2 ∂P)≤32*p*v*(∑ c,(z c:ℝ)^3) := by
  intro D I P s z a U field
  let Q c := cube (fun _ : Fin f × Fin (z c) => p) (fun _ => ⟨hp,p1⟩)
  let W (x : ∀ c,Bits (Fin f × Fin (z c))) (h : ℕ) :=
    ∑ c,a c*normalizedEntry p (z c) h (if columnTime f (z c) (x c)≤h then 1 else 0)
  let l x := running (fun j => W x (u+j)-W x u) v
  let r x := running (fun j => W x (u+j)-W x (u+v)) v
  have aw (c) : |a c|≤z c := by dsimp only [a]; split_ifs <;> simp
  have raw := normalized_columns_maximal z a f u v room hp p1
  have mom := normalized_column_increment_cost z a aw f u v room hp p1 bound
  have near (x) : r x≤2*l x := strip_running_recenter (W x) u v (u+v) (by omega) le_rfl
  have R : (∫ x,(r x)^2 ∂Measure.pi Q)≤4*∫ x,(l x)^2 ∂Measure.pi Q := by
    rw [←integral_const_mul]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro x
    exact (pow_le_pow_left₀ (running_nonneg _ _) (near x) 2).trans_eq (by ring)
  have law : P.map U=Measure.pi Q := (original_physical_row_laws M g pos f order uniq fixed (coin p p1.le)).1
  change (∫ x,(r (U x))^2 ∂P)≤_
  rw [←integral_map (measurable_of_countable U).aemeasurable
    (show AEStronglyMeasurable (fun x => (r x)^2) (P.map U) from (measurable_of_countable _).aestronglyMeasurable),law]
  change (∫ x,(l x)^2 ∂Measure.pi Q)≤4*∫ x,(W x (u+v)-W x u)^2 ∂Measure.pi Q at raw
  change (∫ x,(W x (u+v)-W x u)^2 ∂Measure.pi Q)≤_ at mom
  linarith only [R,raw,mom]
end GTAll.Service
