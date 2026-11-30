import GTAll.EnumerationFixedPartialPairing
import GTAll.LopsidedSimplicity
namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing
variable {E : Type*} [Fintype E] [DecidableEq E]

private def transportPerfect {F : Type*} [Fintype F] [DecidableEq F]
    (e : E ≃ F) (a : Perfect E) : Perfect F :=
  ⟨fun y => e (a.val (e.symm y)),fun _ _ => mem_univ _,by
    intro y _ eq
    exact a.property.moves _ (mem_univ _) (e.injective (eq.trans (e.apply_symm_apply y).symm)),by
    intro y _
    simp only [Equiv.symm_apply_apply,a.property.reverse _ (mem_univ _),Equiv.apply_symm_apply]⟩

private def perfectEquiv {F : Type*} [Fintype F] [DecidableEq F] (e : E ≃ F) : Perfect E ≃ Perfect F where
  toFun := transportPerfect e
  invFun := transportPerfect e.symm
  left_inv a := by apply Subtype.ext; funext x; simp [transportPerfect]
  right_inv b := by apply Subtype.ext; funext y; simp [transportPerfect]

omit [DecidableEq E] in
/-- Every fixed-point-free involution partitions the original finite set
of stubs into pairs. The even cardinality comes from the matching itself. -/
theorem perfect_card_even (a : Perfect E) : Even (Fintype.card E) := by
  classical
  let e := Fintype.equivFin E
  let lo (x : E) := e x < e (a.val x)
  have rev (x : E) := a.property.reverse x (mem_univ _)
  have ne (x : E) : e x ≠ e (a.val x) := fun h => a.property.moves x (mem_univ _) (e.injective h).symm
  have swap (x : E) : lo (a.val x) ↔ ¬ lo x := by
    dsimp only [lo]; rw [rev]; exact ⟨fun h => not_lt_of_ge h.le,fun h => lt_of_le_of_ne (le_of_not_gt h) (ne x).symm⟩
  let b : {x : E // lo x} ≃ {x : E // ¬ lo x} :=
    ⟨fun x => ⟨a.val x.val,fun h => (swap x.val).mp h x.property⟩,
     fun y => ⟨a.val y.val,(swap y.val).mpr y.property⟩,
     fun x => Subtype.ext (rev x.val),fun y => Subtype.ext (rev y.val)⟩
  have total := Fintype.card_congr (Equiv.sumCompl lo)
  rw [Fintype.card_sum,←Fintype.card_congr b] at total
  exact ⟨_,total.symm⟩

open scoped Classical

/-- The exact size of the matching space on every even population of
labelled stubs, including the unique matching of the empty set. -/
theorem perfect_even_cardinality (even : Even (Fintype.card E)) :
    Fintype.card (Perfect E) = Nat.doubleFactorial (Fintype.card E-1) := by
  classical
  obtain ⟨k,hk⟩ := even
  have pop : Fintype.card E=2*k := by omega
  by_cases z : k=0
  · have hz : Fintype.card E=0 := by omega
    letI : IsEmpty E := Fintype.card_eq_zero_iff.mp hz
    let a : Perfect E := ⟨id,fun i => isEmptyElim i,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
    rw [hz]; change Fintype.card (Perfect E)=1
    exact Fintype.card_eq_one_iff.mpr ⟨a,fun f => Subtype.ext (funext fun x => isEmptyElim x)⟩
  · let e : E ≃ Fin (2*k) := Fintype.equivFinOfCardEq pop
    let D : PairingInstance := ⟨1,k,fun _ => 0⟩
    have norm := physical_normalization D (Nat.pos_of_ne_zero z)
    change (Fintype.card (Perfect (Fin (2*k))):ℝ)*((Nat.doubleFactorial (2*k):ℝ)/(2*k).factorial)=1 at norm
    have id : (2*k).factorial=Nat.doubleFactorial (2*k)*Nat.doubleFactorial (2*k-1) := by
      have eq := Nat.factorial_eq_mul_doubleFactorial (2*k-1)
      simpa only [show 2*k-1+1=2*k by omega] using eq
    rw [id,Nat.cast_mul] at norm
    have p : (Nat.doubleFactorial (2*k):ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    have u : (Nat.doubleFactorial (2*k-1):ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    have ratio : (Nat.doubleFactorial (2*k):ℝ)/(Nat.doubleFactorial (2*k)*Nat.doubleFactorial (2*k-1))=
        (Nat.doubleFactorial (2*k-1):ℝ)⁻¹ := by field_simp [p,u]
    rw [ratio,←div_eq_mul_inv] at norm
    rw [Fintype.card_congr (perfectEquiv e),pop]
    exact_mod_cast ((div_eq_iff u).mp norm).trans (one_mul _)

/-- For any compatible family of forced original pairs, the probability
is the ratio of odd double factorials with the correct shrinking
denominators. No independence of disjoint edges is assumed. -/
theorem exact_partial_matching_odds [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)]
    [DiscreteMeasurableSpace (Perfect E)] (s : Finset E) (a : Perfect ↥s) :
    (PMF.uniformOfFintype (Perfect E)).toMeasure.real {f : Perfect E | ∀ x : ↥s,f.val x.val=(a.val x).val} =
      (Nat.doubleFactorial (Fintype.card E-s.card-1):ℝ)/Nat.doubleFactorial (Fintype.card E-1) := by
  classical
  have all := perfect_card_even (Classical.choice (inferInstance : Nonempty (Perfect E)))
  have sub := perfect_card_even a
  have size : Fintype.card {x : E // x∉s}=Fintype.card E-s.card := by simp [Fintype.card_subtype_compl]
  have parity : Even (Fintype.card {x : E // x∉s}) := by
    rw [size]
    simp only [Fintype.card_coe] at sub
    obtain ⟨k,h⟩ := all
    obtain ⟨l,j⟩ := sub
    exact ⟨k-l,by omega⟩
  rw [exact_partial_pairing_mass s a,perfect_even_cardinality all,perfect_even_cardinality parity,size]
end GTAll.Enumeration
