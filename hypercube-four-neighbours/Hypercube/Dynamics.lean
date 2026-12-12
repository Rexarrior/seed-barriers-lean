import Hypercube.Statement
import Mathlib.Tactic
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

namespace Hypercube
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ} {A : Set V}

def Eventually (G : SimpleGraph V) (r : ℕ) (A : Set V) : Set V :=
  {v | ∃ n, v ∈ infectIter G r A n}

theorem eventually_seed : A ⊆ Eventually G r A := fun _ h => ⟨0,h⟩

theorem iter_mono_time (s t : ℕ) (h : s ≤ t) : infectIter G r A s ⊆ infectIter G r A t := by
  induction t, h using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ t _ ih => exact fun _ hx => Or.inl (ih hx)

theorem eventually_spread {v : V} (T : Finset V) (hr : r ≤ T.card)
    (ht : ∀ u ∈ T, G.Adj v u ∧ u ∈ Eventually G r A) : v ∈ Eventually G r A := by
  classical
  choose time htime using fun u : T => (ht u u.property).2
  let t := Finset.univ.sup time
  refine ⟨t+1, Or.inr (hr.trans ?_)⟩
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro u hu
  exact ⟨(ht u hu).1, iter_mono_time _ t (Finset.le_sup (f := time) (Finset.mem_univ ⟨u,hu⟩)) (htime ⟨u,hu⟩)⟩

theorem minimum_le {A : Set V} (h : Percolates G r A) : m G r ≤ A.ncard :=
  Nat.sInf_le ⟨A,rfl,h⟩

theorem minimum_lower {k : ℕ} (h : ∀ A : Set V, Percolates G r A → k ≤ A.ncard) : k ≤ m G r := by
  apply le_csInf
  · exact ⟨_,Set.univ,rfl,fun _ => ⟨0,Set.mem_univ _⟩⟩
  · rintro _ ⟨A,rfl,ha⟩
    exact h A ha

def bits (d x : ℕ) : Fin d → Bool := fun i => x.testBit i.val

theorem bits_inj {d a b : ℕ} (ha : a < 2^d) (hb : b < 2^d) (h : bits d a = bits d b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < d
  · exact congrFun h ⟨i,hi⟩
  · have H : 2^d ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le H), Nat.testBit_lt_two_pow (hb.trans_le H)]

theorem bits_surj (d : ℕ) : Function.Surjective (fun x : Fin (2^d) => bits d x.val) := by
  exact ((Fintype.bijective_iff_injective_and_card _).2
    ⟨fun a b h => Fin.ext (bits_inj a.isLt b.isLt h), by simp⟩).2

theorem bits_flip_adj (d x i : ℕ) (hi : i < d) :
    (hypercube d).Adj (bits d x) (bits d (x ^^^ 2^i)) := by
  have H : DiffOne (bits d x) (bits d (x ^^^ 2^i)) := by
    refine ⟨⟨i,hi⟩, ?_, ?_⟩
    · simp [bits, Nat.testBit_xor, Nat.testBit_two_pow]
    · intro j hj
      have hh : i ≠ j.val := fun e => hj (Fin.ext e.symm)
      simp [bits, Nat.testBit_xor, Nat.testBit_two_pow, hh, Ne.symm hh]
  exact ⟨fun he => H.choose_spec.1 (congrFun he _), Or.inl H⟩

def exactValue (d : ℕ) : ℕ :=
  if d < 4 then 2^d else if d = 5 then 14 else (d*(d^2+3*d+14)+23)/24+1

def ExactMinimum : Prop := ∀ d, m (hypercube d) 4 = exactValue d

end Hypercube
