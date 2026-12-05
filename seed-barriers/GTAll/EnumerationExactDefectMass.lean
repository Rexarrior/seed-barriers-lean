import GTAll.MatchingAtomBound

namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing
open scoped Classical

private theorem uniform_fiber_price {Ω A : Type*} [Fintype Ω] [Nonempty Ω] [Fintype A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (B : Set Ω) (e : Ω ≃ B × A) :
    (PMF.uniformOfFintype Ω).toMeasure.real B=1/(Fintype.card A:ℝ) := by
  classical
  have count := Fintype.card_congr e
  rw [Fintype.card_prod] at count
  have total : 0<Fintype.card Ω := Fintype.card_pos
  have bp : Fintype.card B≠0 := by intro z; rw [z,zero_mul] at count; omega
  have ap : Fintype.card A≠0 := by intro z; rw [z,mul_zero] at count; omega
  rw [measureReal_def,PMF.toMeasure_uniformOfFintype_apply B MeasurableSet.of_discrete,ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  change (Fintype.card B:ℝ)/(Fintype.card Ω:ℝ)=_
  rw [count,Nat.cast_mul]
  apply (div_eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr bp) (Nat.cast_ne_zero.mpr ap)) (Nat.cast_ne_zero.mpr ap)).mpr
  ring

/-- Exact cost of one prescribed matched pair of distinct labelled ends
under the uniform pairing law. -/
theorem exact_single_pair {E : Type*} [Fintype E] [DecidableEq E]
    [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    {x y : E} (xy : x≠y) :
    (PMF.uniformOfFintype (Perfect E)).toMeasure.real {f : Perfect E | f.val x=y}
      =1/((Fintype.card E-1:ℕ):ℝ) := by
  simpa only [Fintype.card_subtype_compl,Fintype.card_unique] using
    uniform_fiber_price _ (forceEquiv x y xy)

/-- Exact joint cost of two disjoint prescribed matched pairs, including
the dependence from sampling original stubs without replacement. -/
theorem exact_two_pairs {E : Type*} [Fintype E] [DecidableEq E]
    [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    {x y u v : E} (xy : x≠y) (uv : u≠v) (xu : x≠u) (xv : x≠v) (yu : y≠u) (yv : y≠v) :
    (PMF.uniformOfFintype (Perfect E)).toMeasure.real {f : Perfect E | f.val x=y ∧ f.val u=v}
      =1/(((Fintype.card E-3:ℕ):ℝ)*((Fintype.card E-1:ℕ):ℝ)) := by
  classical
  let A₁ := {a : E // a≠x}
  let A₂ := {a : E // a≠u ∧ a≠x ∧ a≠y}
  let B : Set (Perfect E) := {f | f.val x=y ∧ f.val u=v}
  let e : Perfect E ≃ B × (A₂ × A₁) := ((forceEquiv x y xy).trans
    ((forceProtected x y u v uv xu xv yu yv).prodCongr (Equiv.refl A₁))).trans (Equiv.prodAssoc B A₂ A₁)
  have ac₁ : Fintype.card A₁=Fintype.card E-1 := by simp [A₁,Fintype.card_subtype_compl]
  have ac₂ : Fintype.card A₂=Fintype.card E-3 := by
    let Z : Finset E := {u,x,y}
    have eqZ : A₂ ≃ {a : E // a∉Z} := Equiv.subtypeEquivProp (by ext a; simp [A₂,Z])
    rw [Fintype.card_congr eqZ,Fintype.card_subtype_compl,Fintype.card_coe]
    simp [Z,xu.symm,yu.symm,xy]
  simpa only [Fintype.card_prod,ac₂,ac₁,Nat.cast_mul] using uniform_fiber_price B e

end GTAll.Enumeration
