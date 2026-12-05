import GTAll.PrescribedMixture
namespace GTAll.Prescribed
open Finset

/-- The empirical average of a two-class degree list, computed on its actual
labelled vertex set. This includes unequal class sizes and empty classes. -/
theorem two_population_moment {n a b : ℕ} (e : Fin n ≃ (Fin a ⊕ Fin b)) (u v : ℕ) (f : ℕ → ℝ) :
    mean (fun i => f (Sum.elim (fun _ => u) (fun _ => v) (e i)))=
    (n:ℝ)⁻¹*((a:ℝ)*f u+(b:ℝ)*f v) := by
  let g : Fin a ⊕ Fin b → ℝ := fun i => f (Sum.elim (fun _ => u) (fun _ => v) i)
  change (Fintype.card (Fin n):ℝ)⁻¹*(∑ i,g (e i))=_
  rw [e.sum_comp,Fintype.card_fin,Fintype.sum_sum_type]
  simp [g,nsmul_eq_mul]

/-- Exact variance of a labelled two-class list at its empirical mean.
The weights a/n and b/n include the rounding of odd populations. -/
theorem two_population_variance {n a b : ℕ} (e : Fin n ≃ (Fin a ⊕ Fin b)) (u v : ℕ) (hn : 0<n) :
    let j (i : Fin n) := Sum.elim (fun _ => u) (fun _ => v) (e i)
    let d := mean (fun i => (j i:ℝ))
    mean (fun i => ((j i:ℝ)-d)^2)=(a:ℝ)*b*((u:ℝ)-v)^2/n^2 := by
  intro j d
  have pop : (n:ℝ)=(a:ℝ)+b := by exact_mod_cast (by simpa using Fintype.card_congr e : n=a+b)
  have nonzero : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have center := two_population_moment e u v (fun z => (z:ℝ))
  change d=_ at center
  have var := two_population_moment e u v (fun z => ((z:ℝ)-d)^2)
  change mean (fun i => ((j i:ℝ)-d)^2)=_ at var
  rw [var,center]
  field_simp [nonzero]
  rw [pop]
  ring
end GTAll.Prescribed
