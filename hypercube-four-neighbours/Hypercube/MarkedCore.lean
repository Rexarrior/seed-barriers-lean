import Hypercube.Statement
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

/-! Finite certificates for the four-neighbour marked construction.
A vertex is its binary expansion and the neighbours are its one-bit flips.
A table of proposed infection times is an untrusted certificate. -/
namespace Hypercube.Marked

def neighbors (d x : Nat) : List Nat :=
  (List.range d).map (fun i => x ^^^ 2^i)

theorem neighbors_nodup (d x : Nat) : (neighbors d x).Nodup := by
  apply List.Nodup.map _ List.nodup_range
  intro i j h
  have hh := congrArg (fun y => x ^^^ y) h
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at hh
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hh

theorem neighbor_bound {d x y : Nat} (hx : x < 2^d) (hy : y ∈ neighbors d x) :
    y < 2^d := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  exact Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) (List.mem_range.mp hi))

/-- The least set containing the initial sites and closed under four distinct
active neighbours, restricted to the encoded cube. -/
inductive Active (d : Nat) (seed : Nat → Bool) : Nat → Prop
  | start {x} : x < 2^d → seed x = true → Active d seed x
  | spread {x} (hx : x < 2^d) (ns : List Nat) (hd : ns.Nodup) (hc : 4 ≤ ns.length)
      (hn : ∀ y ∈ ns, y ∈ neighbors d x) (ha : ∀ y ∈ ns, Active d seed y) : Active d seed x

def flip (x i : Nat) : Nat :=
  let p := 2^i
  let q := x / p
  x%p + p * (if q%2 = 0 then q+1 else q-1)

theorem flip_eq (x i : Nat) : flip x i = x ^^^ 2^i := by
  conv_rhs => rw [← Nat.mod_add_div (x ^^^ 2^i) (2^i), Nat.xor_mod_two_pow, Nat.xor_div_two_pow]
  simp only [Nat.mod_self, Nat.xor_zero, Nat.div_self (Nat.two_pow_pos i)]
  by_cases h : x / 2^i % 2 = 0
  · simp [flip, h, Nat.xor_one_of_even (Nat.even_iff.mpr h)]
  · have ho : Odd (x / 2^i) := Nat.odd_iff.mpr (by omega)
    simp [flip, h, Nat.xor_one_of_odd ho]

def verifyAt (d : Nat) (seed : Nat → Bool) (rank : Nat → Nat) (x : Nat) : Bool :=
  if rank x = 0 then seed x else
    decide (4 ≤ (((List.range d).map (fun i => flip x i)).filter (fun y => decide (rank y < rank x))).length)

theorem rank_sound {d : Nat} {seed : Nat → Bool} {rank : Nat → Nat}
    (h : ∀ x < 2^d, verifyAt d seed rank x = true) :
    ∀ x < 2^d, Active d seed x := by
  intro x hx
  induction ht : rank x using Nat.strong_induction_on generalizing x with
  | h t ih =>
    have hv := h x hx
    by_cases hz : rank x = 0
    · exact .start hx (by simpa [verifyAt, hz] using hv)
    · have ff : (fun i => flip x i) = (fun i => x ^^^ 2^i) := funext (flip_eq x)
      simp only [verifyAt, if_neg hz, decide_eq_true_eq, ff] at hv
      apply Active.spread hx _ ((neighbors_nodup d x).filter _) hv
      · exact fun _ hy => (List.mem_filter.mp hy).1
      intro y hy
      obtain ⟨hm, he⟩ := List.mem_filter.mp hy
      exact ih (rank y) (by simpa [ht] using of_decide_eq_true he)
        y (neighbor_bound hx hm) rfl

/-- Balanced universal check on a consecutive interval of length 2^k. -/
def checkBlock (p : Nat → Bool) : Nat → Nat → Bool
  | 0, a => p a
  | k+1, a => checkBlock p k a && checkBlock p k (a + 2^k)

theorem block_sound {p : Nat → Bool} {k a : Nat} (h : checkBlock p k a = true) :
    ∀ x, a ≤ x → x < a + 2^k → p x = true := by
  induction k generalizing a with
  | zero =>
    intro x h₁ h₂
    have : x = a := by simp at h₂; omega
    simpa [this, checkBlock] using h
  | succ k ih =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    intro x h₁ h₂
    rw [pow_succ] at h₂
    by_cases hx : x < a + 2^k
    · exact ih hl x h₁ hx
    · exact ih hr x (by omega) (by omega)

theorem certified {d : Nat} {seed : Nat → Bool} {rank : Nat → Nat}
    (h : checkBlock (verifyAt d seed rank) d 0 = true) : ∀ x < 2^d, Active d seed x :=
  rank_sound fun x hx => block_sound h x (Nat.zero_le _) (by simpa using hx)

/-- Each leaf packs 32 eight-bit times. Descending a fork consumes the low
address bit. The last five address bits select a byte in the leaf. -/
inductive Table
  | leaf (bytes : Nat)
  | fork (even odd : Table)

def Table.get : Table → Nat → Nat
  | .leaf bytes, x => (bytes / 2^(8*x)) % 256
  | .fork e o, x => if x % 2 = 0 then e.get (x/2) else o.get (x/2)

def markedSeed (n : Nat) (paid : List Nat) (x : Nat) :=
  decide (x < 2^n) || paid.contains x

def singletonLayer (n x : Nat) : Bool :=
  [1,2,4].contains (x / 2^n)

def MarkedBase (n : Nat) (paid : List Nat) : Prop :=
  paid.Nodup ∧ paid.length = 1 + (16 + 9*n + 3*(n*(n-1)/2) + 3)/4 ∧
  (∀ x ∈ paid, 2^n ≤ x ∧ x < 2^(n+3)) ∧
  ((paid.filter (singletonLayer n)).map (· % 16)).Perm [1,2,4,8] ∧
  ∀ x < 2^(n+3), Active (n+3) (markedSeed n paid) x

end Hypercube.Marked
