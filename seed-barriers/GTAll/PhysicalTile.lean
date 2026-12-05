import GTAll.ClockTileBudget
import GTAll.ClockQueueMargins

namespace GTAll.ClockMargins
open Finset MeasureTheory GTAll.Clocks GTAll.ClockQueue
set_option autoImplicit false

abbrev ClockInput {V : Type*} (deg : V → ℕ) :=
  (Finset V × (V → ℕ)) × (∀ i,Fin (deg i) → ℝ)

noncomputable def inputLaw {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (Finset V)] [DiscreteMeasurableSpace (Finset V)]
    (deg : V → ℕ) (ν : V → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (a : ℕ) (ha : a≤Fintype.card V) : Measure (ClockInput deg) :=
  ((seeds a ha).prod (Measure.pi ν)).prod (Measure.pi (fun i => Measure.pi (fun _ : Fin (deg i) => lifetime)))

noncomputable def stopped {n k : ℕ} [Nonempty (Fin (endCount k))] {deg : Fin n → ℕ}
    (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i))) (z : ClockInput deg) :=
  haltTime (fun v => (idx v).1) z.1.2 z.1.1 k (originalTime idx z.2)

noncomputable def sampleQueue {n k : ℕ} [Nonempty (Fin (endCount k))] {deg : Fin n → ℕ}
    (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i))) (z : ClockInput deg) (u : ℝ) : ℝ :=
  let w := originalTime idx z.2
  let p := activePrefix (fun v => (idx v).1) z.1.2 z.1.1 k ∅ (GTAll.Clocks.priorityList (Tuple.sort w))
  ((endCount k:ℝ)-1-2*(ringsBy w p u:ℝ))-(∑ i,nonseedRow deg z.1.1 u i (z.2 i,z.1.2 i))

noncomputable def testDrift {n k : ℕ} (deg : Fin n → ℕ) (ν : Fin n → Measure ℕ) (a : ℕ) (u : ℝ) : ℝ :=
  (endCount k:ℝ)*Real.exp (-2*u)-meanProfile deg ν a u

def deviation {n k : ℕ} [Nonempty (Fin (endCount k))] {deg : Fin n → ℕ}
    (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i))) (ν : Fin n → Measure ℕ)
    (a : ℕ) (l r e : ℝ) : Set (ClockInput deg) := {z | ∃ u∈Set.Icc l r,u≤stopped idx z ∧
      4*e+1< |sampleQueue idx z u-testDrift (k:=k) deg ν a u|}

/-- A single bound, independent of the time tile and the finite graph,
    on the actual preconditioning stopped queue under original clock rows. -/
theorem physical_tile (L β ρ B C : ℝ) (lp : 0<L) (bp : 0<β) (b1 : β<1) (rp : 0<ρ) (Bp : 0<B) (Cp : 0≤C) :
    ∃ C' c : ℝ,0<C' ∧ 0<c ∧ ∀ (n k : ℕ) [Nonempty (Fin n)] [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (deg : Fin n → ℕ) (ν : Fin n → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i))) (a : ℕ) (ha : a≤Fintype.card (Fin n))
    {d s u r : ℝ} (q : Zone),1≤d → (endCount k:ℝ)=n*d →
    (∀ i,(deg i:ℝ)≤2*d) → (∀ i,(ν i).real {1}≤C/d) → (∀ i,∀ᵐ j ∂ν i,0<j) →
    0<a → (a:ℝ)≤B*n/d^4 → Tile q L β n d s u r →
    let e := tileError q ρ n d s
    1≤e → (inputLaw deg ν a ha).real (deviation idx ν a u r e)≤C'*(1+d^2)*Real.exp (-c*(n/d^5)) := by
  obtain ⟨v,j,a',w,A,vp,jp,ap,wp,Ap,table⟩ := tile_parameters L β ρ B C lp bp b1 rp Bp Cp
  obtain ⟨C',c,cp,c0,cost⟩ := exponent_cost v j a' w A (clockTime β) vp jp ap wp Ap
  refine ⟨C',c,cp,c0,?_⟩
  intro n k _ _ _ _ deg ν _ idx a ha d s u r q d1 mean cap atoms positive apos budget tile
  dsimp only
  intro size
  have ep := zero_lt_one.trans_le size
  have hn : 0<n := Fintype.card_fin n ▸ Fintype.card_pos
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have dp : 0<d := by linarith
  have mp : 0<(endCount k:ℝ) := mean.symm ▸ mul_pos np dp
  have data := table q n deg ν a hn d1 cap atoms budget tile
  have upper := queue_concentration deg ν k idx tile.left tile.ordered (by positivity : 0<2*d)
    size cap positive apos ha
  change (inputLaw deg ν a ha).real (deviation idx ν a u r (tileError q ρ n d s))≤_ at upper
  simp only [Fintype.card_fin] at upper
  apply upper.trans
  have zero : 0≤hitProb r := (clock_time_hit (tile.left.trans tile.ordered)).1.1
  exact cost (a=n) ep mp (tile.left.trans tile.ordered) tile.horizon np dp (by linarith : 1≤2*d)
    (variance_budget_nonneg deg ν zero) (by exact_mod_cast apos) (by positivity) data.1 data.2.1 data.2.2.1
    (by simpa only [mean] using data.2.2.2.1) data.2.2.2.2

end GTAll.ClockMargins
