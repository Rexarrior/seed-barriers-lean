import Hypercube.SyncTime
import Hypercube.MarkedCore

/-! Packed synchronous dynamics for finite hypercube witnesses. Bit `x` of a
state records whether the vertex with binary address `x` is infected. -/
namespace Hypercube.Time.SmallCertificate

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

abbrev Word (d : ℕ) := Fin (2 ^ d)

variable {d : ℕ}

/-- Interpret the bits relative to the prescribed centre. -/
def decode (o : Vertex d) (x : Word d) : Vertex d := fun i => bits d x.val i ^^ o i

theorem decode_injective (o : Vertex d) : Function.Injective (decode o) := by
  intro x y h
  apply Fin.ext
  apply bits_inj x.isLt y.isLt
  funext i
  exact Bool.xor_left_inj.mp (congrFun h i)

theorem decode_surjective (o : Vertex d) : Function.Surjective (decode o) := by
  refine ((Fintype.bijective_iff_injective_and_card _).2 ⟨decode_injective o, ?_⟩).2
  simp

def support (x : Word d) : Finset (Fin d) := Finset.univ.filter (fun i => bits d x.val i = true)

def flip (x : Word d) (i : Fin d) : Word d :=
  ⟨x.val ^^^ 2 ^ i.val, Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by decide) i.isLt)⟩

private theorem flip_other (x : Word d) {i j : Fin d} (h : j ≠ i) :
    bits d (flip x i).val j = bits d x.val j := by
  have hij : i.val ≠ j.val := fun e => h (Fin.ext e.symm)
  simp [flip, bits, Nat.testBit_xor, hij]

private theorem flip_at (x : Word d) (i : Fin d) :
    bits d (flip x i).val i = !bits d x.val i := by
  simp [flip, bits, Nat.testBit_xor]

private theorem flip_injective (x : Word d) : Function.Injective (flip x) := by
  intro i j h
  by_contra hij
  have he := congrArg (fun y : Word d => bits d y.val i) h
  rw [flip_at, flip_other x hij] at he
  cases hx : bits d x.val i <;> simp [hx] at he

private theorem adj_iff_flip (o : Vertex d) (x y : Word d) :
    (hypercube d).Adj (decode o x) (decode o y) ↔ ∃ i : Fin d, flip x i = y := by
  have toDiff : (hypercube d).Adj (decode o x) (decode o y) →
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
      have hd : bits d x.val i ≠ bits d y.val i := fun e => hi (congrArg (· ^^ o i) e)
      simp only [decode, flip_at, Bool.xor_left_inj]
      cases hx : bits d x.val i <;> cases hy : bits d y.val i <;> simp [hx, hy] at hd ⊢
    · simpa only [decode, flip_other x hji] using hj j hji
  · rintro ⟨i, rfl⟩
    have hi : decode o x i ≠ decode o (flip x i) i := by
      simp only [decode, flip_at, ne_eq, Bool.xor_left_inj]
      cases bits d x.val i <;> decide
    exact ⟨fun e => hi (congrFun e i), Or.inl ⟨i, hi, fun j hj => by
      simp only [decode, flip_other x hj]⟩⟩

/-- Bits in the state mask whose vertex address has the given coordinate. -/
private def directionMask : ℕ → ℕ → Bool → ℕ
  | 0, _, b => if b then 0 else 1
  | d + 1, i, b =>
      if i = d then
        let half := 2 ^ (2 ^ d) - 1
        if b then half <<< (2 ^ d) else half
      else
        let half := directionMask d i b
        half ||| (half <<< (2 ^ d))

private theorem directionMask_outside {d i x : ℕ} {b : Bool} (hx : 2 ^ d ≤ x) :
    (directionMask d i b).testBit x = false := by
  induction d generalizing x with
  | zero =>
    have h : x ≠ 0 := by omega
    cases b
    · change (2 ^ 0).testBit x = false
      exact Nat.testBit_two_pow_of_ne (Ne.symm h)
    · simp [directionMask]
  | succ d ih =>
    rw [pow_succ] at hx
    have hle : 2 ^ d ≤ x := by omega
    have hsub : 2 ^ d ≤ x - 2 ^ d := by omega
    by_cases h : i = d
    · cases b <;> simp [directionMask, h, hle, hsub, Nat.not_lt_of_ge]
    · simp [directionMask, h, hle, ih hle, ih hsub]

private theorem directionMask_bit {d i x : ℕ} (hi : i < d) (hx : x < 2 ^ d) (b : Bool) :
    (directionMask d i b).testBit x = (x.testBit i == b) := by
  induction d generalizing x with
  | zero => omega
  | succ d ih =>
    rw [pow_succ] at hx
    by_cases h : i = d
    · subst i
      by_cases hlow : x < 2 ^ d
      · have hb := Nat.testBit_lt_two_pow hlow
        cases b <;> simp [directionMask, hb, hlow, Nat.not_le_of_lt hlow]
      · have hb : x.testBit d = true :=
          Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by rwa [pow_succ])
        have hs : x - 2 ^ d < 2 ^ d := by omega
        cases b <;> simp [directionMask, hb, hlow, hs, show 2 ^ d ≤ x by omega]
    · have hlt : i < d := by omega
      by_cases hlow : x < 2 ^ d
      · simp [directionMask, h, ih hlt hlow, Nat.not_le_of_lt hlow]
      · have hle : 2 ^ d ≤ x := by omega
        have hsub : x - 2 ^ d < 2 ^ d := by omega
        have he : x.testBit i = (x - 2 ^ d).testBit i := by
          conv_lhs => rw [show x = 2 ^ d + (x - 2 ^ d) by omega]
          exact Nat.testBit_two_pow_add_gt hlt _
        have high_zero := directionMask_outside (i := i) (b := b) hle
        simp [directionMask, h, hle, high_zero, ih hlt hsub, he]

private theorem xor_power {x i : ℕ} :
    x ^^^ 2 ^ i = if x.testBit i then x - 2 ^ i else x + 2 ^ i := by
  have hm := Nat.mod_add_div x (2 ^ i)
  have hy := Nat.mod_add_div (x ^^^ 2 ^ i) (2 ^ i)
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, Nat.mod_self, Nat.div_self (Nat.two_pow_pos i),
    Nat.xor_zero] at hy
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x / 2 ^ i % 2 = 1
  · have ho := Nat.odd_iff.mpr h
    have hpos : 0 < x / 2 ^ i := Nat.pos_of_ne_zero (fun he => by simp [he] at h)
    rw [if_pos (by simp [h])]
    rw [Nat.xor_one_of_odd ho] at hy
    have hmul := Nat.mul_sub_one (2 ^ i) (x / 2 ^ i)
    have hle : 2 ^ i ≤ 2 ^ i * (x / 2 ^ i) := Nat.le_mul_of_pos_right _ hpos
    omega
  · have he := Nat.even_iff.mpr (by omega : x / 2 ^ i % 2 = 0)
    rw [if_neg (by simp [h])]
    rw [Nat.xor_one_of_even he, Nat.mul_succ] at hy
    omega

private def neighborPlane (d : ℕ) (B : ℕ) (i : Fin d) : ℕ :=
  ((B >>> (2 ^ i.val)) &&& directionMask d i.val false) |||
    ((B <<< (2 ^ i.val)) &&& directionMask d i.val true)

private theorem neighborPlane_bit (B : ℕ) (x : Word d) (i : Fin d) :
    (neighborPlane d B i).testBit x.val = B.testBit (flip x i).val := by
  simp only [neighborPlane, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, directionMask_bit i.isLt x.isLt, flip, xor_power]
  cases h : x.val.testBit i.val
  · simp [Nat.add_comm]
  · have hle : 2 ^ i.val ≤ x.val := by
      by_contra! hlt
      rw [Nat.testBit_lt_two_pow hlt] at h
      contradiction
    simp [hle]

/-- At each vertex the four bit planes record the four threshold predicates
for the neighbours processed so far. -/
private structure Thresholds where
  one : ℕ
  two : ℕ
  three : ℕ
  four : ℕ

private def countPlanes : List ℕ → Thresholds
  | [] => ⟨0, 0, 0, 0⟩
  | B :: rest =>
    let C := countPlanes rest
    ⟨C.one ||| B, C.two ||| (C.one &&& B), C.three ||| (C.two &&& B),
      C.four ||| (C.three &&& B)⟩

private theorem threshold_succ (n k : ℕ) :
    (decide (k + 1 ≤ n) || decide (k ≤ n)) = decide (k + 1 ≤ n + 1) := by
  by_cases hk : k ≤ n
  · simp [hk, show k + 1 ≤ n + 1 by omega]
  · simp [hk, show ¬k + 1 ≤ n by omega, show ¬k + 1 ≤ n + 1 by omega]

private theorem countPlanes_bit (planes : List ℕ) (x : ℕ) :
    let C := countPlanes planes
    let n := planes.countP (fun B => B.testBit x)
    C.one.testBit x = decide (1 ≤ n) ∧ C.two.testBit x = decide (2 ≤ n) ∧
      C.three.testBit x = decide (3 ≤ n) ∧ C.four.testBit x = decide (4 ≤ n) := by
  induction planes with
  | nil => simp [countPlanes]
  | cons B rest ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only [countPlanes, Nat.testBit_or, Nat.testBit_and, h1, h2, h3, h4,
      List.countP_cons]
    cases B.testBit x
    · simp
    · simp only [Bool.and_true, Bool.or_true, if_true]
      exact ⟨by simp, threshold_succ _ 1, threshold_succ _ 2, threshold_succ _ 3⟩

def step (d : ℕ) (B : ℕ) : ℕ :=
  B ||| (countPlanes ((List.finRange d).map (neighborPlane d B))).four

def rounds (d B : ℕ) : ℕ → ℕ
  | 0 => B
  | n + 1 => step d (rounds d B n)

def realization (o : Vertex d) (B : ℕ) : Set (Vertex d) :=
  {y | ∃ x : Word d, B.testBit x.val = true ∧ decode o x = y}

theorem mem_realization (o : Vertex d) (B : ℕ) (x : Word d) :
    decode o x ∈ realization o B ↔ B.testBit x.val = true := by
  constructor
  · rintro ⟨y, hy, he⟩
    rwa [← decode_injective o he]
  · intro h
    exact ⟨x, h, rfl⟩

private def activeDirections (B : ℕ) (x : Word d) : Finset (Fin d) :=
  Finset.univ.filter (fun i => B.testBit (flip x i).val = true)

private theorem neighbor_count (o : Vertex d) (B : ℕ) (x : Word d) :
    ((hypercube d).neighborSet (decode o x) ∩ realization o B).ncard =
      (activeDirections B x).card := by
  classical
  let f := decode o ∘ flip x
  have h : (hypercube d).neighborSet (decode o x) ∩ realization o B =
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

private theorem directionCount_eq (B : ℕ) (x : Word d) :
    ((List.finRange d).map (neighborPlane d B)).countP (fun P => P.testBit x.val) =
      (activeDirections B x).card := by
  rw [List.countP_map]
  simp only [Function.comp_def, neighborPlane_bit]
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange d).filter _), List.toFinset_filter]
  simp only [List.toFinset_finRange, activeDirections]

/-- The packed update agrees with every round of the original vertex process. -/
theorem realization_rounds (o : Vertex d) (B n : ℕ) :
    infectIter (hypercube d) 4 (realization o B) n = realization o (rounds d B n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change infectStep (hypercube d) 4 (infectIter (hypercube d) 4 (realization o B) n) = _
    rw [ih]
    ext v
    obtain ⟨x, rfl⟩ := decode_surjective o v
    simp only [infectStep, Set.mem_union, Set.mem_ofPred_eq, mem_realization, neighbor_count,
      rounds, step, Nat.testBit_or, (countPlanes_bit _ _).2.2.2, directionCount_eq,
      Bool.or_eq_true, decide_eq_true_eq]

/-- Pack the explicit list of seed addresses into the initial state. -/
def pack : List (Word d) → ℕ
  | [] => 0
  | x :: rest => (2 ^ x.val) ||| pack rest

private theorem pack_bit (L : List (Word d)) (x : Word d) :
    (pack L).testBit x.val = true ↔ x ∈ L := by
  induction L with
  | nil => simp [pack]
  | cons y ys ih =>
    rw [pack, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih,
      List.mem_cons]
    exact or_congr ⟨fun e => Fin.ext e.symm, fun e => congrArg Fin.val e.symm⟩ Iff.rfl

theorem realization_pack (o : Vertex d) (L : List (Word d)) :
    realization o (pack L) = decode o '' (L.toFinset : Set (Word d)) := by
  ext y
  obtain ⟨x, rfl⟩ := decode_surjective o y
  simp only [mem_realization, pack_bit, Set.mem_image, Finset.mem_coe, List.mem_toFinset]
  exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨z, hz, he⟩ => decode_injective o he ▸ hz⟩

theorem card_pack (o : Vertex d) (L : List (Word d)) (hd : L.Nodup) :
    (realization o (pack L)).ncard = L.length := by
  rw [realization_pack, Set.ncard_image_of_injective _ (decode_injective o), Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hd]

theorem radius_pack (o : Vertex d) (L : List (Word d)) {R : ℕ}
    (h : ∀ x ∈ L, (support x).card ≤ R) :
    ∀ x ∈ realization o (pack L), dist x o ≤ R := by
  rintro _ ⟨x, hx, rfl⟩
  have he : dist (decode o x) o = (support x).card := by
    unfold dist support
    apply congrArg Finset.card
    apply Finset.ext
    intro i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, decode]
    exact (by decide : ∀ b c : Bool, ((b ^^ c) ≠ c) ↔ b = true) _ _
  rw [he]
  exact h x ((pack_bit L x).mp hx)

def fullMask (d : ℕ) : ℕ := 2 ^ (2 ^ d) - 1

theorem full_of_rounds (o : Vertex d) {B n : ℕ} (h : rounds d B n = fullMask d) :
    infectIter (hypercube d) 4 (realization o B) n = Set.univ := by
  rw [realization_rounds, h]
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨x, rfl⟩ := decode_surjective o y
  simp [mem_realization, fullMask, x.isLt]

theorem not_full_of_bit (o : Vertex d) {B n : ℕ} (x : Word d)
    (h : (rounds d B n).testBit x.val = false) :
    infectIter (hypercube d) 4 (realization o B) n ≠ Set.univ := by
  intro hf
  have hm : decode o x ∈ infectIter (hypercube d) 4 (realization o B) n :=
    hf ▸ Set.mem_univ _
  rw [realization_rounds, mem_realization, h] at hm
  contradiction

end Hypercube.Time.SmallCertificate
