import GTAll.BootstrapConditioning
import GTAll.ClockExpectation
import GTAll.ClockJumps

namespace GTAll.Clocks

open Finset MeasureTheory GTAll.ClockQueue GTAll.Pairing GTAll.ERCenter

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The path clauses of the manuscript lemma use the actual complete mate
    function. Time, stopped prefix and signed queue are all given explicitly. -/
def PathConclusion {n : ℕ} [Nonempty (Fin n)] (owner : Fin n → V) (R : V → ℕ) (S : Finset V)
    (k : ℕ) (even : n=2*k) :=
    ∀ᵐ time ∂Measure.pi (fun _ : Fin n => lifetime),
      let p := activePrefix owner R S k ∅ (priorityList (Tuple.sort time))
      let τ := haltTime owner R S k time
      let f := pairMate (allPairs owner R S k time)
      let W := fun u => (n:ℤ)-1-2*(ringsBy time p u:ℤ)
      let Q := fun u => W u-(inactive owner R S (expiredSet time u):ℤ)
      W 0=(n:ℤ)-1 ∧ 0<τ ∧
        (∀ a∈p,W (time a.2)=((n:ℤ)-1-2*(ringsBefore time p (time a.2):ℤ))-2) ∧
        (∀ u,0≤u → u<τ → 0≤Q u) ∧ Q τ= -1 ∧
        ∃ s b,Journey owner R S time 0 univ ∅ τ s b p ∧
          ∀ (simple : SimpleEnds owner f) [DecidableRel (matchGraph owner f (output_is_pairing owner R S k even time).1 simple).Adj],
            active owner R S b=GTAll.closure (matchGraph owner f (output_is_pairing owner R S k even time).1 simple) R S

theorem physical_path {n : ℕ} [Nonempty (Fin n)] (owner : Fin n → V) (R : V → ℕ) (S : Finset V)
    (k : ℕ) (even : n=2*k) (incident : ∃ e,owner e∈S) : PathConclusion owner R S k even := by
  filter_upwards [physical_queue owner R S k even incident,physical_jumps owner R S k even] with time queue jump
  obtain ⟨start,pos,wait,final,s,b,journey,closed⟩ := queue
  exact ⟨start,pos,jump,wait,final,s,b,journey,fun simple _ => closed _ (output_is_pairing owner R S k even time).1
    simple (output_is_pairing owner R S k even time).2.1⟩

/-- All conclusions of lem:fm-clocks for a prescribed finite degree sequence.
    e enumerates precisely the original half-edges, including empty vertex rows.
    The probabilistic and pathwise parts share their time, owner, and H definitions. -/
theorem uniform_completed_pairing {n : ℕ} [Nonempty (Fin n)] (d : V → ℕ) (e : Fin n ≃ (Σ i,Fin (d i)))
    (ν : V → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    [MeasurableSpace (Finset V)] [DiscreteMeasurableSpace (Finset V)]
    (a : ℕ) (ha : a≤Fintype.card V) (k : ℕ) (even : n=2*k) :
    let owner := fun z => (e z).1
    let P := Measure.pi (fun i => clockRowLaw (d i) (ν i))
    let M := ∑ i,(d i:ℝ)
    let α := a/(Fintype.card V:ℝ)
    let clock := fun (w : ∀ i,(Fin (d i) → ℝ) × ℕ) => originalTime e (fun i => (w i).1)
    (∀ (R : V → ℕ) (S : Finset V) (time : Fin n → ℝ), Mate univ (pairMate (allPairs owner R S k time))) ∧
    (∀ (R : V → ℕ) (S : Finset V) (f : Fin n → Fin n), Mate univ f →
      (Measure.pi (fun _ : Fin n => lifetime)).real {time | pairMate (allPairs owner R S k time)=f}=
        (Nat.doubleFactorial (2*k):ℝ)/n.factorial) ∧
    (∀ (R : V → ℕ) (S : Finset V), (∃ z,owner z∈S) → PathConclusion owner R S k even) ∧
    (∀ u : ℝ, 0≤u → (lifetime.map (expired u)).real {true}=hitProb u ∧
      P.map (fun w i => (row owner (expiredSet (clock w) u) i).card)=
        Measure.pi (fun i => GTAll.Marks.binomLaw (Fin (d i)) (lifetime.map (expired u)))) ∧
    (∀ u : ℝ,0≤u →
      let F := vertexResponse d (fun i => thresholdCDF (ν i)) (hitProb u)
      let H := fun (w : Finset V × (∀ i,(Fin (d i) → ℝ) × ℕ)) =>
        (inactive owner (fun i => (w.2 i).2) w.1 (expiredSet (clock w.2) u):ℝ)
      (∫ w,H w ∂(seeds a ha).prod P)=(1-α)*M*(1-hitProb u)*(1-F) ∧
      M*Real.exp (-2*u)-(∫ w,H w ∂(seeds a ha).prod P)=M*(1-hitProb u)*(α+(1-α)*F-hitProb u)) := by
  have card := Fintype.card_congr e
  simp only [Fintype.card_fin,Fintype.card_sigma] at card
  have pos : 0<n := Fintype.card_fin n ▸ Fintype.card_pos
  have hm : 0<∑ i,(d i:ℝ) := by exact_mod_cast (card ▸ pos : 0<∑ i,d i)
  dsimp only
  exact ⟨fun R S time => (output_is_pairing _ R S k even time).1,
    fun R S f => output_probability _ R S k even f,
    fun R S => physical_path _ R S k even,
    fun u hu => ⟨expired_parameter hu,physical_counts d e ν u⟩,
    fun _ hu => physical_drift d e ν a ha hm hu⟩

end GTAll.Clocks
