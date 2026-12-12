import Hypercube.SyncTime
import Hypercube.SixTimeCertificate
import Hypercube.Q6
import Hypercube.Rank

/-! Synchronous time bounds for minimum four-neighbour percolating sets in `Q₆`.
The upper bound is a kernel-checked vertex certificate. The exact optimal time
is isolated below as a consequence of a separate deadline-five proposition. -/
namespace Hypercube.Time

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open SixCertificate (Word decode decode_surjective support realization rounds seeds)

/-- The verified mask, placed around any prescribed centre. -/
def sixWitness (o : Vertex 6) : Set (Vertex 6) := realization o seeds

theorem six_minimum : m (hypercube 6) 4 = 18 :=
  le_antisymm upper_6 (by simpa using rank_lower 6)

private theorem dist_decode (o : Vertex 6) (x : Word) : dist (decode o x) o = (support x).card := by
  unfold dist support
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  simp only [decode]
  cases bits 6 x.val i <;> cases o i <;> decide

/-- The cumulative infections at times zero through six, on `infectIter`. -/
theorem six_witness_round_sizes (o : Vertex 6) :
    (List.range 7).map (fun n => (infectIter (hypercube 6) 4 (sixWitness o) n).ncard) =
      [18, 30, 36, 48, 57, 63, 64] := by
  simpa only [sixWitness, SixCertificate.realization_rounds, SixCertificate.card_realization]
    using SixCertificate.checked

private theorem six_witness_size_at (o : Vertex 6) {n : ℕ} (hn : n < 7) :
    (infectIter (hypercube 6) 4 (sixWitness o) n).ncard =
      ([18, 30, 36, 48, 57, 63, 64] : List ℕ)[n] := by
  have h := congrArg (fun l : List ℕ => l[n]?) (six_witness_round_sizes o)
  simpa [List.getElem?_eq_getElem, hn] using h

theorem six_witness_minimum (o : Vertex 6) : (sixWitness o).ncard = m (hypercube 6) 4 := by
  rw [six_minimum]
  exact six_witness_size_at o (n := 0) (by decide)

theorem six_witness_radius (o : Vertex 6) : ∀ x ∈ sixWitness o, dist x o ≤ 4 := by
  rintro _ ⟨x, hx, rfl⟩
  rw [dist_decode]
  exact SixCertificate.checked_radius x hx

theorem six_witness_full (o : Vertex 6) :
    infectIter (hypercube 6) 4 (sixWitness o) 6 = Set.univ := by
  have h := six_witness_size_at o (n := 6) (by decide)
  apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
  rw [h, Set.ncard_univ, Nat.card_eq_fintype_card]
  simp

theorem six_witness_not_full_five (o : Vertex 6) :
    infectIter (hypercube 6) 4 (sixWitness o) 5 ≠ Set.univ := by
  intro h
  have hc := six_witness_size_at o (n := 5) (by decide)
  rw [h, Set.ncard_univ, Nat.card_eq_fintype_card] at hc
  norm_num at hc

private theorem time_ge_of_not_full_five {A : Set (Vertex 6)}
    (h : infectIter (hypercube 6) 4 A 5 ≠ Set.univ) : 6 ≤ time A := by
  unfold time
  refine le_iInf fun n => le_iInf fun hFull => ?_
  have hn : 6 ≤ n := by
    by_contra! hEarly
    apply h
    apply Set.eq_univ_of_univ_subset
    simpa only [hFull] using iter_mono_time (G := hypercube 6) (A := A) (r := 4) n 5 (by omega)
  exact_mod_cast hn

/-- The exact synchronous time of this particular witness, for every centre. -/
theorem six_witness_time (o : Vertex 6) : time (sixWitness o) = 6 :=
  le_antisymm (time_le (six_witness_full o)) (time_ge_of_not_full_five (six_witness_not_full_five o))

/-- A radius-three percolator needs at least twenty seeds. -/
theorem six_radius_three_seed_lower {A : Set (Vertex 6)} {o : Vertex 6}
    (hA : Percolates (hypercube 6) 4 A) (hR : ∀ x ∈ A, dist x o ≤ 3) : 20 ≤ A.ncard := by
  classical
  let B : Finset Word := Finset.univ.filter (fun x => decode o x ∈ A)
  have hReal : realization o B = A := by
    ext v
    obtain ⟨x, rfl⟩ := decode_surjective o v
    simp [SixCertificate.mem_realization, B]
  rw [← hReal, SixCertificate.card_realization]
  refine SixCertificate.card_ge_twenty_of_small_support (B := B) ?_ ?_
  · intro x hx
    rw [← dist_decode o]
    exact hR _ (by simpa [B] using hx)
  · intro x
    obtain ⟨n, hn⟩ := hA (decode o x)
    rw [← hReal, SixCertificate.realization_rounds, SixCertificate.mem_realization] at hn
    exact ⟨n, hn⟩

/-- The witness has minimum containing radius four, even when the centre varies. -/
theorem six_witness_radius_lower (o centre : Vertex 6) :
    ∃ x ∈ sixWitness o, 4 ≤ dist x centre := by
  by_contra! hRadius
  have hPerc : Percolates (hypercube 6) 4 (sixWitness o) := by
    intro v
    exact ⟨6, by rw [six_witness_full]; exact Set.mem_univ v⟩
  have hCard := six_radius_three_seed_lower hPerc (fun x hx => Nat.le_of_lt_succ (hRadius x hx))
  rw [six_witness_minimum, six_minimum] at hCard
  omega

/-- No minimum percolator can be contained in a ball of radius at most three. -/
theorem six_tR_eq_top (o : Vertex 6) {R : ℕ} (hR : R ≤ 3) : tR 6 R o = ⊤ := by
  apply top_unique
  unfold tR time
  refine le_iInf fun A => le_iInf fun hCard => le_iInf fun hRadius =>
    le_iInf fun n => le_iInf fun hFull => ?_
  have hA : Percolates (hypercube 6) 4 A := fun v => ⟨n, hFull ▸ Set.mem_univ v⟩
  have hLower := six_radius_three_seed_lower hA (fun x hx => (hRadius x hx).trans hR)
  rw [hCard, six_minimum] at hLower
  omega

theorem six_tR_le_six (o : Vertex 6) {R : ℕ} (hR : 4 ≤ R) : tR 6 R o ≤ 6 := by
  rw [← six_witness_time o]
  exact tR_le (six_witness_minimum o) (fun x hx => (six_witness_radius o x hx).trans hR)

theorem six_t_le_six : t 6 ≤ 6 :=
  (t_le_tR 6 4 (fun _ => false)).trans (six_tR_le_six _ le_rfl)

/-- The outstanding lower bound on the original dynamics. The journal's
rank argument reduces it to independent 18-sets, which the external program
checks by parity orbits. The exact optimality theorems take this as a hypothesis. -/
def SixDeadlineFiveExcluded : Prop :=
  ∀ A : Set (Vertex 6), A.ncard = 18 → infectIter (hypercube 6) 4 A 5 ≠ Set.univ

theorem six_t_eq_six_of_deadline (h : SixDeadlineFiveExcluded) : t 6 = 6 := by
  refine le_antisymm six_t_le_six ?_
  unfold t
  refine le_iInf fun A => le_iInf fun hCard => time_ge_of_not_full_five (h A ?_)
  simpa only [six_minimum] using hCard

theorem six_tR_eq_six_of_deadline (h : SixDeadlineFiveExcluded) (o : Vertex 6) {R : ℕ}
    (hR : 4 ≤ R) : tR 6 R o = 6 := by
  refine le_antisymm (six_tR_le_six o hR) ?_
  rw [← six_t_eq_six_of_deadline h]
  exact t_le_tR 6 R o

end Hypercube.Time
