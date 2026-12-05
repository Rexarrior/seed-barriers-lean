import GTAll.AnnealedOriginalWindow
import GTAll.SeedNesting

namespace GTAll.ERCenter
open MeasureTheory Finset GTAll.SeedCoupling GTAll.Marks GTAll.Clocks

/-- First budget on one order of the same labelled vertices. The sentinel
n+1 handles an arbitrary target greater than the number of vertices. -/
noncomputable def firstPrefixHit {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R : Fin n → ℕ) (π : Equiv.Perm (Fin n)) (b : ℕ) : ℕ := by
  classical
  exact Nat.find (p:=fun k => (∃ hk : k≤n,b≤(closure G R (segment hk π)).card) ∨ k=n+1)
    (show ∃ k, (∃ hk : k≤n,b≤(closure G R (segment hk π)).card) ∨ k=n+1 from ⟨n+1,Or.inr rfl⟩)

/-- Exact identity in the manuscript between the first crossing by budget
k and activation of that k-prefix. It holds graph by graph. -/
theorem first_prefix_hit_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R : Fin n → ℕ) (π : Equiv.Perm (Fin n)) (b k : ℕ) (hk : k≤n) :
    firstPrefixHit G R π b≤k ↔ b≤(closure G R (segment hk π)).card := by
  classical
  let existsHit : ∃ j,(∃ hj : j≤n,b≤(closure G R (segment hj π)).card) ∨ j=n+1 := ⟨n+1,Or.inr rfl⟩
  change Nat.find existsHit≤k ↔ _
  constructor
  · intro le
    rcases Nat.find_spec existsHit with ⟨h,success⟩|sentinel
    · exact success.trans (card_le_card (coupled_closure G R h hk le π))
    · omega
  · intro success
    exact Nat.find_min' _ (Or.inl ⟨hk,success⟩)

/-- A fixed prefix of the one-permutation process has exactly the
activation law for an independent uniform exact-size seed draw. -/
theorem first_prefix_probability {n : ℕ} (k : Fin (n+1)) (b : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    let U := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
    let θ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    (U.prod P).real {z | firstPrefixHit (graph z.2.2) z.2.1 z.1 b≤k.val}=
      (θ.prod P).real {z | b≤(closure (graph z.2.2) z.2.1 z.1).card} := by
  intro U θ P
  let hk := Nat.le_of_lt_succ k.isLt
  let E := {z : Finset (Fin n) × ((Fin n → ℕ) × (Address n (Fin n) → Bool)) | b≤(closure (graph z.2.2) z.2.1 z.1).card}
  have law : MeasurePreserving (segment hk) U θ := ⟨measurable_of_countable _,segment_law hk⟩
  have eq : {z : Equiv.Perm (Fin n) × ((Fin n → ℕ) × (Address n (Fin n) → Bool)) |
      firstPrefixHit (graph z.2.2) z.2.1 z.1 b≤k.val}=Prod.map (segment hk) id ⁻¹' E := by
    ext z
    exact first_prefix_hit_iff _ _ _ _ _ hk
  rw [eq]
  exact congrArg ENNReal.toReal ((law.prod (MeasurePreserving.id P)).measure_preimage E.to_countable.measurableSet.nullMeasurableSet)

end GTAll.ERCenter
