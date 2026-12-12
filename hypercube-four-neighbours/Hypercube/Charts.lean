import Hypercube.Alignment
import Hypercube.Fibres
namespace Hypercube.Alignment
open Fibres (addressCode addressEquiv)
private theorem recode {k : ℕ} (a : Cube k) : bits k (addressCode a) = a :=
  (addressEquiv k).apply_symm_apply a

/-- Order the four distinguished axes as 6, 7, 3, 2 in the 12-cube. -/
def perm12 (i : Fin 12) : Fin 12 :=
  (![6,7,3,2,4,5,0,1,8,9,10,11] : Fin 12 → Fin 12) i

theorem perm12_inj : Function.Injective perm12 := by decide +kernel

theorem shape4 (a : Cube 4) (h : ([2, 1, 7, 11] : List ℕ).contains (addressCode a)) :
    ∃ j : Fin 4, ∀ i, xor (a i) (bits 4 3 i) = decide (j.val = (i).val) := by
  have H (x : ℕ) (hx : x ∈ ([2, 1, 7, 11] : List ℕ)) :
      ∃ j : Fin 4, ∀ i : Fin 4, xor (bits 4 x i) (bits 4 3 i) = decide (j.val = (i).val) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> decide +kernel
  simpa only [recode] using H (addressCode a) (List.contains_iff_mem.mp h)

theorem shape8 (a : Cube 8) (h : ([228, 231, 225, 237] : List ℕ).contains (addressCode a)) :
    ∃ j : Fin 4, ∀ i, xor (a i) (bits 8 229 i) = decide (j.val = (i).val) := by
  have H (x : ℕ) (hx : x ∈ ([228, 231, 225, 237] : List ℕ)) :
      ∃ j : Fin 4, ∀ i : Fin 8, xor (bits 8 x i) (bits 8 229 i) = decide (j.val = (i).val) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> decide +kernel
  simpa only [recode] using H (addressCode a) (List.contains_iff_mem.mp h)

theorem shape12 (a : Cube 12) (h : ([137, 73, 193, 205] : List ℕ).contains (addressCode a)) :
    ∃ j : Fin 4, ∀ i, xor (a i) (bits 12 201 i) = decide (j.val = (perm12 i).val) := by
  have H (x : ℕ) (hx : x ∈ ([137, 73, 193, 205] : List ℕ)) :
      ∃ j : Fin 4, ∀ i : Fin 12, xor (bits 12 x i) (bits 12 201 i) = decide (j.val = (perm12 i).val) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> decide +kernel
  simpa only [recode] using H (addressCode a) (List.contains_iff_mem.mp h)
end Hypercube.Alignment
