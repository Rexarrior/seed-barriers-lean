import Hypercube.MarkedStructure
import Hypercube.MarkedCore
import Mathlib.Data.Fin.Tuple.Basic

namespace Hypercube.MarkedFamily
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

def decode (n x : Nat) : Cube 3 × Cube n :=
  (fun i => x.testBit (n+i.val), bits n x)

theorem decode_inj {n a b : Nat} (ha : a < 2^(n+3)) (hb : b < 2^(n+3))
    (h : decode n a = decode n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact congrFun (congrArg Prod.snd h) ⟨i,hi⟩
  by_cases ht : i < n+3
  · have hh := congrFun (congrArg Prod.fst h) (⟨i-n,by omega⟩ : Fin 3)
    change a.testBit (n+(i-n)) = b.testBit (n+(i-n)) at hh
    simpa [show n+(i-n)=i by omega] using hh
  · have H : 2^(n+3) ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le H), Nat.testBit_lt_two_pow (hb.trans_le H)]

theorem decode_surj (n : Nat) : Function.Surjective (fun x : Fin (2^(n+3)) => decode n x.val) := by
  refine ((Fintype.bijective_iff_injective_and_card _).mpr ?_).2
  exact ⟨fun a b h => Fin.ext (decode_inj a.isLt b.isLt h),by simp [Fintype.card_pi_const,pow_add,Nat.mul_comm]⟩

theorem decode_adj {n x y : Nat} (h : y ∈ Marked.neighbors (n+3) x) :
    (adj 3 (decode n x).1 (decode n y).1 ∧ (decode n x).2 = (decode n y).2) ∨
    ((decode n x).1 = (decode n y).1 ∧ adj n (decode n x).2 (decode n y).2) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have hb := List.mem_range.mp hi
  by_cases hn : i < n
  · right
    refine ⟨?_,bits_flip_adj n x i hn⟩
    funext j
    simp [decode,Nat.testBit_xor,Nat.testBit_two_pow,show i ≠ n+j.val by omega]
  · left
    have H : DiffOne (decode n x).1 (decode n (x ^^^ 2^i)).1 := by
      refine ⟨⟨i-n,by omega⟩, ?_, ?_⟩
      · simp [decode,Nat.testBit_xor,Nat.testBit_two_pow,show n+(i-n)=i by omega]
      · intro j hj
        have hh : i ≠ n+j.val := by
          intro e
          apply hj
          exact Fin.ext (by change j.val = i-n; omega)
        simp [decode,Nat.testBit_xor,Nat.testBit_two_pow,hh]
    refine ⟨⟨fun he => H.choose_spec.1 (congrFun he _), Or.inl H⟩,?_⟩
    funext j
    simp [decode,bits,Nat.testBit_xor,Nat.testBit_two_pow,show i ≠ j.val by omega]

theorem decode_low {n x : Nat} (h : x < 2^n) : (decode n x).1 = zeroCube := by
  funext j
  have hh : 2^n ≤ 2^(n+j.val) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.testBit_lt_two_pow (h.trans_le hh)

theorem adj_of_diffOne {d} {a b : Cube d} (h : DiffOne a b) : adj d a b :=
  ⟨fun he => h.choose_spec.1 (congrFun he _), Or.inl h⟩

theorem diffOne_of_adj {d} {a b : Cube d} (h : adj d a b) : DiffOne a b := by
  rcases h.2 with h|h
  · exact h
  obtain ⟨i,hi,h⟩ := h
  exact ⟨i,hi.symm,fun j hj => (h j hj).symm⟩

end Hypercube.MarkedFamily
