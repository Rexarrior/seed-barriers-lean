import GTAll.EnumerationAfterExposedPairs
namespace GTAll.Enumeration
open Finset Real GTAll.Pairing GTAll.GraphPorts
open scoped Classical

/-- Finite form of the printed O(d³/n) logarithmic error after exposure.
The cap on the number of removed pairs and the original maximum ensure
positivity and sparsity of the remaining matching problem. -/
theorem residual_history_log_error (D : PairingInstance) {n d : ℝ} (dp : 0<d)
    (mean : D.total=n*d) (pop : 20480*d≤n) (deg : (D.maximum:ℝ)≤2*d)
    (f : Perfect (Fin (2*D.pairs))) (X : Finset (Fin (2*D.pairs))) (once : Disjoint X (X.image f.val))
    (early : 4*(X.card:ℝ)≤n*d) :
    let R := (X ∪ X.image f.val)ᶜ
    ∃ e : Fin (2*(D.pairs-X.card)) ≃ ↥R,
      let T : PairingInstance := ⟨D.vertices,D.pairs-X.card,fun j => D.owner (e j).val⟩
      let ν := T.factorialSum 2/T.total
      T.total=n*d-2*X.card ∧ 0<T.simpleMass ∧
        |log T.simpleMass+ν/2+ν^2/4|≤64704*d^3/n := by
  intro R
  obtain ⟨e,sum,cap,_⟩ := remaining_ends_after_exposed_pairs D f X once
  refine ⟨e,?_⟩
  intro T ν
  change T.total=D.total-2*X.card at sum
  rw [mean] at sum
  have half : n*d/2≤T.total := by linarith only [sum,early]
  have np : 0<n := lt_of_lt_of_le (by positivity) pop
  have tp : 0<T.total := (half_pos (mul_pos np dp)).trans_le half
  have k : 0<2*T.pairs := by
    have h : (0:ℝ)<2*T.pairs := tp
    exact_mod_cast h
  let j : Fin (2*T.pairs) := ⟨0,k⟩
  let v := T.owner j
  haveI : Nonempty (Port T.owner v) := ⟨⟨j,rfl⟩⟩
  have one : 1≤T.maximum := (show 0<T.degree v from Fintype.card_pos).trans_le (le_sup (mem_univ v))
  have bound : (T.maximum:ℝ)≤2*d := (show (T.maximum:ℝ)≤D.maximum by exact_mod_cast cap).trans deg
  have size : 2560*(T.maximum:ℝ)^2≤T.total := by
    have sq := pow_le_pow_left₀ (Nat.cast_nonneg T.maximum) bound 2
    nlinarith only [sq,mul_le_mul_of_nonneg_right pop dp.le,half]
  have res := uniform_original_simplicity_log_bound T one (by unfold PairingInstance.total at size; exact_mod_cast size)
  refine ⟨sum,res.1,res.2.trans ?_⟩
  apply (div_le_div_iff₀ tp np).mpr
  have pow := pow_le_pow_left₀ (Nat.cast_nonneg T.maximum) bound 4
  have first := mul_le_mul_of_nonneg_right pow np.le
  have last := mul_le_mul_of_nonneg_left half (pow_nonneg dp.le 3)
  nlinarith only [first,last]
end GTAll.Enumeration
