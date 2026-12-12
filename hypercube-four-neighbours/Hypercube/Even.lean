import Hypercube.LayoutCost
import Hypercube.Nested
import Hypercube.Budget
import Hypercube.Q6
import Hypercube.Small
import Hypercube.Rank

/-! Exact-size four-neighbour seeds in even dimensions. -/
namespace Hypercube.Even
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Fibres (Cube Frame layout addressCode)

/-- Only levels strictly below four need to be nested. -/
structure Family (t : ℕ) where
  S : ℕ → Set (Cube t)
  zero : S 0 = ∅
  one : (S 1).ncard = 1
  two : (S 2).ncard = Budget.two t
  three : (S 3).ncard = Budget.three t
  four : (S 4).ncard = Budget.target t
  nested : ∀ i j, i ≤ j → j < 4 → S i ⊆ S j
  percolates : ∀ j ≤ 4, Percolates (hypercube t) j (S j)

private def withFour (q : ℕ) (D : Nested.Family (6*q))
    (A : Set (Cube (6*q))) (ha : A.ncard = Budget.target (6*q))
    (hp : Percolates (hypercube (6*q)) 4 A) : Family (6*q) where
  S j := if j = 4 then A else D.S j
  zero := D.zero
  one := D.one
  two := D.two
  three := D.three
  four := ha
  nested i j hij hj := by
    simpa [show i ≠ 4 by omega,show j ≠ 4 by omega] using D.nested i j hij (by omega)
  percolates j hj := by
    by_cases h : j = 4
    · subst j; simpa using hp
    · simpa [h] using D.percolates j (by omega)

private def frame (k t : ℕ) : Frame k t (hypercube (k+t)) where
  site := (Fin.appendEquiv k t).toEmbedding
  across := fun h => Fibres.appendAcross _ h
  within := fun h => Fibres.appendWithin _ h

private theorem raw_bounded (a b c d : List ℕ) (x : ℕ) : Fibres.rawLabel a b c d x ≤ 4 := by
  unfold Fibres.rawLabel
  split_ifs <;> decide

private theorem build {k t : ℕ} (D : Family t) (lab : ℕ → ℕ) (hb : ∀ n, lab n ≤ 4)
    (cert : ∀ a : Cube k, Fibres.Derives k (lab ∘ addressCode) (fun _ => False) a 4) :
    Percolates (hypercube (k+t)) 4 (layout (frame k t) D.S (lab ∘ addressCode)) := by
  intro v
  obtain ⟨⟨a,x⟩,rfl⟩ := (Fin.appendEquiv k t).surjective v
  exact Fibres.label_sound (A := layout (frame k t) D.S (lab ∘ addressCode)) (frame k t) D.S D.nested D.percolates _ (fun b => hb _)
    (fun b y hy => ⟨b,y,hy,rfl⟩) (fun _ => False) (fun _ h => h.elim)
    (cert a) x (by simp [Fibres.sites])

private theorem block (q k : ℕ) (hk : k = 4 ∨ k = 8 ∨ k = 12) (D : Family (6*q)) :
    ∃ A : Set (Cube (k+6*q)), A.ncard = Budget.target (k+6*q) ∧
      Percolates (hypercube (k+6*q)) 4 A := by
  have hc := Budget.labelled_cost q k hk
  rcases hk with rfl|rfl|rfl
  · refine ⟨_,?_,build D Fibres.initial4 (raw_bounded _ _ _ _) Fibres.ordinary4⟩
    rw [Fibres.layout4_cost D.S _ D.zero,D.one,D.two,D.three,D.four,Nat.add_comm 4]
    norm_num at hc ⊢
    omega
  · refine ⟨_,?_,build D Fibres.initial8 (raw_bounded _ _ _ _) Fibres.ordinary8⟩
    rw [Fibres.layout8_cost D.S _ D.zero,D.one,D.two,D.three,D.four,Nat.add_comm 8]
    norm_num at hc ⊢
    omega
  · refine ⟨_,?_,build D Fibres.initial12 (raw_bounded _ _ _ _) Fibres.ordinary12⟩
    rw [Fibres.layout12_cost D.S _ D.zero,D.one,D.two,D.three,D.four,Nat.add_comm 12]
    norm_num at hc ⊢
    omega

private theorem six : ∃ A : Set (Cube 6), A.ncard = Budget.target 6 ∧ Percolates (hypercube 6) 4 A := by
  have eq : m (hypercube 6) 4 = Budget.target 6 := le_antisymm upper_6 (rank_lower 6)
  rw [← eq]
  exact Nat.sInf_mem (s := {n | ∃ A : Set (Cube 6), A.ncard = n ∧ Percolates (hypercube 6) 4 A})
    ⟨_,Set.univ,rfl,fun x => ⟨0,Set.mem_univ x⟩⟩

private theorem multiple (q : ℕ) :
    ∃ A : Set (Cube (6*q)), A.ncard = Budget.target (6*q) ∧ Percolates (hypercube (6*q)) 4 A := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    match q with
    | 0 => exact ⟨Set.univ,by simp [Budget.target,Cube],fun x => ⟨0,Set.mem_univ x⟩⟩
    | 1 => exact six
    | p+2 =>
      obtain ⟨A,ha,hp⟩ := ih p (by omega)
      have step := block p 12 (by simp) (withFour p (Nested.family p) A ha hp)
      rwa [show 6*(p+2) = 12+6*p by omega]

/-- Seed sets for levels zero through four, including the zero-dimensional suffix. -/
noncomputable def family (q : ℕ) : Family (6*q) :=
  withFour q (Nested.family q) (multiple q).choose (multiple q).choose_spec.1 (multiple q).choose_spec.2

theorem upper (d : ℕ) (hd : 4 ≤ d) (he : d % 2 = 0) : m (hypercube d) 4 ≤ Budget.target d := by
  by_cases zero : d % 6 = 0
  · obtain ⟨q,rfl⟩ : ∃ q, d = 6*q := ⟨d/6,by omega⟩
    obtain ⟨A,hc,hp⟩ := multiple q
    exact hc ▸ minimum_le hp
  · obtain ⟨k,q,hk,rfl⟩ : ∃ k q, (k = 4 ∨ k = 8 ∨ k = 12) ∧ d = k + 6*q := by
      by_cases h : d % 6 = 4
      · exact ⟨4,d/6,by simp,by omega⟩
      · exact ⟨8,(d-8)/6,by simp,by omega⟩
    obtain ⟨A,hc,hp⟩ := block q k hk (family q)
    exact hc ▸ minimum_le hp

/-- The minimum in every even dimension, including the two subthreshold cubes. -/
theorem exact_even (d : ℕ) (he : d % 2 = 0) :
    m (hypercube d) 4 = if d < 4 then 2^d else Budget.target d := by
  split
  · exact Hypercube.small_exact d ‹d < 4›
  · exact le_antisymm (upper d (by omega) he) (Hypercube.rank_lower d)

end Hypercube.Even
