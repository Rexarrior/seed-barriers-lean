import Hypercube.Dynamics
import Hypercube.MarkedCore

/-! A synchronous vertex certificate for the six-dimensional cube. -/
namespace Hypercube.Time.SixCertificate

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

abbrev Word := Fin (2 ^ 6)
abbrev Point := Fin 6 → Bool

/-- Interpret the bits relative to the prescribed centre. -/
def decode (o : Point) (x : Word) : Point := fun i => bits 6 x.val i ^^ o i

theorem decode_injective (o : Point) : Function.Injective (decode o) := by
  intro x y h
  apply Fin.ext
  apply bits_inj x.isLt y.isLt
  funext i
  exact Bool.xor_left_inj.mp (congrFun h i)

theorem decode_surjective (o : Point) : Function.Surjective (decode o) := by
  refine ((Fintype.bijective_iff_injective_and_card _).2 ⟨decode_injective o, ?_⟩).2
  simp

def support (x : Word) : Finset (Fin 6) := Finset.univ.filter (fun i => bits 6 x.val i = true)

def flip (x : Word) (i : Fin 6) : Word :=
  ⟨x.val ^^^ 2 ^ i.val, Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by decide) i.isLt)⟩

private theorem flip_other (x : Word) {i j : Fin 6} (h : j ≠ i) :
    bits 6 (flip x i).val j = bits 6 x.val j := by
  have hij : i.val ≠ j.val := fun e => h (Fin.ext e.symm)
  simp [flip, bits, Nat.testBit_xor, hij]

private theorem flip_at (x : Word) (i : Fin 6) :
    bits 6 (flip x i).val i = !bits 6 x.val i := by
  simp [flip, bits, Nat.testBit_xor]

private theorem flip_injective (x : Word) : Function.Injective (flip x) := by
  intro i j h
  by_contra hij
  have he := congrArg (fun y : Word => bits 6 y.val i) h
  rw [flip_at, flip_other x hij] at he
  cases hx : bits 6 x.val i <;> simp [hx] at he

private theorem adj_iff_flip (o : Point) (x y : Word) :
    (hypercube 6).Adj (decode o x) (decode o y) ↔ ∃ i : Fin 6, flip x i = y := by
  have toDiff : (hypercube 6).Adj (decode o x) (decode o y) →
      DiffOne (decode o x) (decode o y) := by
    rintro ⟨_, h | ⟨i, hi, hj⟩⟩
    · exact h
    · exact ⟨i, hi.symm, fun j hji => (hj j hji).symm⟩
  constructor
  · intro h
    obtain ⟨i, hi, hj⟩ := toDiff h
    refine ⟨i, decode_injective o ?_⟩
    funext j
    by_cases hji : j = i
    · subst j
      have hd : bits 6 x.val i ≠ bits 6 y.val i := fun e => hi (congrArg (· ^^ o i) e)
      simp only [decode, flip_at, Bool.xor_left_inj]
      cases hx : bits 6 x.val i <;> cases hy : bits 6 y.val i <;> simp [hx, hy] at hd ⊢
    · simpa only [decode, flip_other x hji] using hj j hji
  · rintro ⟨i, rfl⟩
    have hi : decode o x i ≠ decode o (flip x i) i := by
      simp only [decode, flip_at, ne_eq, Bool.xor_left_inj]
      cases bits 6 x.val i <;> decide
    exact ⟨fun e => hi (congrFun e i), Or.inl ⟨i, hi, fun j hj => by
      simp only [decode, flip_other x hj]⟩⟩

/-- Count active directions using the previous full snapshot. -/
def activeDirections (B : Finset Word) (x : Word) : Finset (Fin 6) :=
  Finset.univ.filter (fun i => flip x i ∈ B)

def step (B : Finset Word) : Finset Word :=
  B ∪ Finset.univ.filter (fun x => 4 ≤ (activeDirections B x).card)

def rounds (B : Finset Word) : ℕ → Finset Word
  | 0 => B
  | n + 1 => step (rounds B n)

def realization (o : Point) (B : Finset Word) : Set Point := decode o '' (B : Set Word)

theorem mem_realization (o : Point) (B : Finset Word) (x : Word) :
    decode o x ∈ realization o B ↔ x ∈ B := by
  constructor
  · rintro ⟨y, hy, he⟩
    rwa [← decode_injective o he]
  · intro h
    exact ⟨x, h, rfl⟩

theorem card_realization (o : Point) (B : Finset Word) : (realization o B).ncard = B.card := by
  rw [realization, Set.ncard_image_of_injective _ (decode_injective o), Set.ncard_coe_finset]

theorem neighbor_count (o : Point) (B : Finset Word) (x : Word) :
    ((hypercube 6).neighborSet (decode o x) ∩ realization o B).ncard = (activeDirections B x).card := by
  classical
  let f := decode o ∘ flip x
  have h : (hypercube 6).neighborSet (decode o x) ∩ realization o B =
      ↑((activeDirections B x).image f) := by
    ext v
    obtain ⟨y, rfl⟩ := decode_surjective o v
    simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, adj_iff_flip, mem_realization,
      Finset.mem_coe, Finset.mem_image, activeDirections, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      exact ⟨i, h, rfl⟩
    · rintro ⟨i, hi, hy⟩
      have he := decode_injective o hy
      exact ⟨⟨i, he⟩, he ▸ hi⟩
  rw [h, Set.ncard_coe_finset, Finset.card_image_of_injective _
    ((decode_injective o).comp (flip_injective x))]

/-- The executable update gives equality with the original synchronous dynamics. -/
theorem realization_rounds (o : Point) (B : Finset Word) (n : ℕ) :
    infectIter (hypercube 6) 4 (realization o B) n = realization o (rounds B n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change infectStep (hypercube 6) 4 (infectIter (hypercube 6) 4 (realization o B) n) = _
    rw [ih]
    ext v
    obtain ⟨x, rfl⟩ := decode_surjective o v
    simp [infectStep, rounds, step, mem_realization, neighbor_count]

private def mask : Nat := 0x8014126806686881

/-- The journal's mask, normalized by translating its centre (word 7) to zero. -/
def seeds : Finset Word := Finset.univ.filter (fun x => mask.testBit (x.val ^^^ 7))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The sequence includes round zero. All computations are reduced by Lean's kernel. -/
theorem checked : (List.range 7).map (fun n => (rounds seeds n).card) =
    [18, 30, 36, 48, 57, 63, 64] := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem checked_radius : ∀ x : Word, x ∈ seeds → (support x).card ≤ 4 := by
  decide +kernel

private def triples : Finset Word := Finset.univ.filter (fun x => (support x).card = 3)

set_option maxRecDepth 8192 in
private theorem card_triples : triples.card = 20 := by
  decide +kernel

private theorem support_injective : Function.Injective support := by
  intro x y he
  apply Fin.ext
  apply bits_inj x.isLt y.isLt
  funext i
  have h : (bits 6 x.val i = true) ↔ (bits 6 y.val i = true) := by
    simpa [support] using (show i ∈ support x ↔ i ∈ support y by rw [he])
  cases hx : bits 6 x.val i <;> cases hy : bits 6 y.val i <;> simp_all

private theorem face_seeds {s : Finset (Fin 6)} (hs : s.card = 3) {B : Finset Word}
    (hB : ∀ x : Word, ∃ n, x ∈ rounds B n) : ∃ x ∈ B, s ⊆ support x := by
  classical
  by_contra! hEmpty
  have staysEmpty (n : ℕ) : ∀ x ∈ rounds B n, ¬(s ⊆ support x) := by
    induction n with
    | zero => exact hEmpty
    | succ n ih =>
      intro x hx hFace
      have hx' : x ∈ rounds B n ∨ 4 ≤ (activeDirections (rounds B n) x).card := by
        simpa [rounds, step] using hx
      rcases hx' with hOld | hNew
      · exact ih x hOld hFace
      · have hDirs : activeDirections (rounds B n) x ⊆ s := by
          intro i hi
          by_contra his
          have hActive : flip x i ∈ rounds B n := by simpa [activeDirections] using hi
          apply ih (flip x i) hActive
          intro j hj
          have hji : j ≠ i := fun e => his (e ▸ hj)
          simpa [support, flip_other x hji] using hFace hj
        have hc := Finset.card_le_card hDirs
        omega
  obtain ⟨v, hv⟩ := decode_surjective (fun _ => false) (fun i => decide (i ∈ s))
  obtain ⟨n, hn⟩ := hB v
  apply staysEmpty n v hn
  intro j hj
  have hvj := congrFun hv j
  simpa [support, decode, hj] using hvj

/-- Each face specified by three displaced coordinates requires its own seed
if all seeds are at distance at most three. -/
theorem card_ge_twenty_of_small_support {B : Finset Word}
    (hRadius : ∀ x ∈ B, (support x).card ≤ 3)
    (hFull : ∀ x : Word, ∃ n, x ∈ rounds B n) : 20 ≤ B.card := by
  rw [← card_triples]
  apply Finset.card_le_card
  intro x hx
  have hx3 : (support x).card = 3 := by simpa [triples] using hx
  obtain ⟨y, hy, hxy⟩ := face_seeds hx3 hFull
  have he : support x = support y :=
    Finset.eq_of_subset_of_card_le hxy (hx3 ▸ hRadius y hy)
  rwa [support_injective he]

end Hypercube.Time.SixCertificate
