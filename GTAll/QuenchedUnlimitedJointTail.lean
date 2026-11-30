import GTAll.QuenchedJointFieldObservation
import GTAll.QuenchedUnlimitedDeadlineTail
import GTAll.QuenchedUnlimitedClockMeasurability
import GTAll.QuenchedNumericalCompletedRows
import GTAll.MeasurableEnergy
namespace GTAll.Service
open Finset MeasureTheory GTAll.Energy GTAll.Path GTAll.Quenched GTAll.Revealment GTAll.Marks
open Classical
variable {V C Ω : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C] [MeasurableSpace Ω]

set_option maxHeartbeats 6000000
set_option maxRecDepth 3000
omit [Fintype C] in
private theorem unrestricted_history_state (M : Model V C) (ord : List (C×V)) (b : Edges V) (t : ℝ) :
    fullHistory M ord b t=(fullState M ord b t).history := rfl

omit [Fintype C] in
private theorem frozen_clock_columns (M : Model V C) (δ : V → ℝ) {f n : ℕ} (x : PhysicalCell V f n → Bool) :
    wordColumns (withDelay M δ) x=wordColumns M x := rfl

omit [Fintype C] in
private theorem uncapped_columns (M : Model V C) (k l : ℕ) {f n : ℕ} (x : PhysicalCell V f n → Bool) :
    wordColumns ({withCaps M k l with deadline:=none}) x=wordColumns M x := rfl

attribute [local irreducible] physicalWord originalField fullHistory ordinaryMass randomEdges liftFree coin expectedMass

/-- Actual joint scalar comparison. The conditional error from the reference
is paid once by the full original deadline failure. -/
theorem original_unrestricted_joint_scalar_tail (M : Model V C) (g : Geometry M) (pos : ∀ i∈M.slow,0<M.threshold i)
    (order : List (C×V)) (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (scan : ∀ i,i∈M.scan) (d : V → Ω → ℝ) (md : ∀ i,Measurable (d i)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : ℝ) (f u v : ℕ) (room : u+v≤f) {p D : ℝ} (hp : 0<p) (p1 : p<1)
    (size : ∀ c,((members M c).card:ℝ)≤D) (inv : ∀ c,(survivalFactor p (members M c).card (u+v))⁻¹≤2)
    (w α a₀ : ℝ) (ap : 0<a₀) :
    let R := {withCaps M (Fintype.card V) (Fintype.card V+1) with deadline:=none}
    let I := randomEdges M.slow
    let J := PhysicalCell V f (Fintype.card V)
    let Q := cube (fun _ : ↥I => p) (fun _ => ⟨hp,p1⟩)
    let P := Measure.pi (fun _ : ↥I ⊕ J => coin p p1.le)
    let s := initial order ∅
    let z c := (members M c).card
    let b (x : Bits (↥I⊕J)) := liftFree I (fun e => x (.inl e))
    let A ω := withDelay M (fun i => d i ω)
    let U x ω := wordColumns M (physicalWord (withDelay R (fun i => d i ω)) (b x) f (Fintype.card V) s (fun i => x (.inr i)))
    let Z x ω := (ordinaryMass z s.seen f (U x ω) (u+v):ℝ)-expectedMass M s.seen p (u+v)
    let bad := {y : Bits ↥I × Ω | let G := liftFree I y.1
      let h := (M.slow∩labels (fullHistory (A y.2) order G τ)).card
      h<u ∨ u+v<h}
    (P.prod μ).real {y | a₀≤|(originalField (A y.2) order (b y.1) τ p α-α*Z y.1 y.2)/w|}≤
      (2*(α/w)^2*(32*p*v*(∑ c,(z c:ℝ)^3)+(2*((u+v:ℕ):ℝ)*p*D)^2*(((u+v:ℕ):ℝ)*p)*(∑ c,(z c:ℝ)^3)))/a₀^2+
        (Q.prod μ).real bad := by
  intro R I J Q P s z b A U Z bad
  let large := {r : ℝ×ℝ | a₀≤|(r.1-r.2)/w|}
  let loss := large.indicator (fun _ => (1:ℝ))
  have ml : MeasurableSet large := measurableSet_le measurable_const ((measurable_fst.sub measurable_snd).div_const w).abs
  have bounds r : 0≤loss r ∧ loss r≤4 := by by_cases m : r∈large <;> simp [loss,m]
  have zm x : Measurable (Z x) := by
    have measurableRow := unrestricted_completed_column_measurable R rfl d md order (b x) f
      (fun i => x (.inr i)) (fun cols => (ordinaryMass z s.seen f cols (u+v):ℝ)-expectedMass M s.seen p (u+v))
    simpa only [Z,U,R,uncapped_columns] using measurableRow
  let fields (y : Bits (↥I⊕J) × Ω) := (originalField (A y.2) order (b y.1) τ p α,α*Z y.1 y.2)
  have fm : Measurable fields := (measurable_from_prod_countable (f:=fun y : Ω × Bits (↥I⊕J) => fields (y.2,y.1))
    (fun x => (measurable_field M d md order (b x) τ p α).prodMk ((zm x).const_mul α))).comp measurable_swap
  let gate (used : Finset V) : ℝ := if (M.slow∩used).card<u ∨ u+v<(M.slow∩used).card then 1 else 0
  let obs (y : Bits ↥I × Ω) := gate (labels (fullHistory (A y.2) order (liftFree I y.1) τ))
  have sectionM (x : Bits ↥I) : Measurable (fun ω => obs (x,ω)) := by
    simp only [obs,A,unrestricted_history_state]
    exact measurable_full_observation M d md order (liftFree I x) τ (fun used _ _ => gate used)
  have om : Measurable obs := (measurable_from_prod_countable (f:=fun y : Ω × Bits ↥I => obs (y.2,y.1))
    sectionM).comp measurable_swap
  have eq : bad=obs ⁻¹' {1} := by
    ext y
    simp only [bad,Set.mem_setOf_eq,Set.mem_preimage,Set.mem_singleton_iff,obs,gate]
    split_ifs <;> simp_all only [one_ne_zero,zero_ne_one,eq_self]
  have joint : (∫ y,loss (fields y) ∂P.prod μ)=(P.prod μ).real (fields ⁻¹' large) :=
    integral_indicator_one (ml.preimage fm)
  change (P.prod μ).real (fields ⁻¹' large)≤_
  rw [←joint,←one_mul ((Q.prod μ).real bad)]
  let price (x : Bits (↥I⊕J)) (ω : Ω) := loss (fields (x,ω))
  apply joined_field_error_price (coin p p1.le) μ price
    (fun x => (measurable_const.indicator ml).comp (fm.comp (measurable_const.prodMk measurable_id)))
    (fun x ω => bounds _) bad (by rw [eq]; exact om (measurableSet_singleton 1)) _ 1
  intro ω
  let value (x : Bits (↥I⊕J)) := fields (x,ω)
  have marginal : (∫ x,price x ω ∂P)=P.real (value ⁻¹' large) := integral_indicator_one (Set.to_countable _).measurableSet
  rw [marginal,one_mul]
  have geo : Geometry (A ω) := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  have step := unrestricted_terminal_word_deadline_tail (A ω) geo pos order uniq fixed scan τ f u v room hp p1 size inv w α a₀ ap
  dsimp only at step
  simpa only [value,fields,large,Set.preimage_setOf_eq,Set.mem_setOf_eq,bad,Z,U,A,R,z,s,b,J,I,P,uncapped_columns,frozen_clock_columns,withCaps,withDelay,expectedMass,members] using step
end GTAll.Service
