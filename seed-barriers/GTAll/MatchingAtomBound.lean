import GTAll.MatchingDefects

namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing
open scoped Classical
set_option autoImplicit false

variable {E V : Type*} [Fintype E] [DecidableEq E]

noncomputable def nearDefects (owner : E → V) (i : DefectIndex E) :=
  univ.filter (fun j => admissible owner j ∧ ¬Disjoint (ends i) (ends j))

noncomputable def defectCost (owner : E → V) (i : DefectIndex E) : ℝ :=
  if admissible owner i then
    match i with
    | .inl _ => 2/(Fintype.card E:ℝ)
    | .inr _ => 4/(Fintype.card E:ℝ)^2
  else 0

private theorem free_ports (owner : E → V) (i : DefectIndex E) (T : Finset (DefectIndex E))
    (disj : Disjoint T (nearDefects owner i)) :
    ∀ j∈T,admissible owner j → ∀ z∈ends i,z∉ends j := by
  intro j hj valid z hz next
  have same : ¬Disjoint (ends i) (ends j) := fun h => Finset.disjoint_left.mp h hz next
  exact Finset.disjoint_left.mp disj hj (mem_filter.mpr ⟨mem_univ _,valid,same⟩)

theorem matching_atom_bound [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) (large : 6≤Fintype.card E) (i : DefectIndex E) (T : Finset (DefectIndex E))
    (disj : Disjoint T (nearDefects owner i)) :
    let μ := (PMF.uniformOfFintype (Perfect E)).toMeasure
    μ.real (defect owner i ∩ avoids (defect owner) T)≤defectCost owner i*μ.real (avoids (defect owner) T) := by
  classical
  let μ := (PMF.uniformOfFintype (Perfect E)).toMeasure
  let G := avoids (defect owner) T
  have free := free_ports owner i T disj
  have largeR : 6≤(Fintype.card E:ℝ) := by exact_mod_cast large
  have pop : 0<(Fintype.card E:ℝ) := by linarith
  dsimp only
  by_cases good : admissible owner i
  · rcases i with ⟨x,y⟩|⟨⟨x,u⟩,⟨y,v⟩⟩
    · let A := {a : E // a≠x}
      have ac : Fintype.card A=Fintype.card E-1 := by simp [A,Fintype.card_subtype_compl]
      haveI : Nonempty A := ⟨⟨y,good.1.symm⟩⟩
      let B : Set (Perfect E) := {f | f.val x=y}
      have incl : defect owner (.inl (x,y))⊆B := fun _ h => h.2 (x,y) (by simp [constraints])
      have est := forcing_probability B G (forceEquiv x y good.1) (fun f h => force_keeps_disjoint f T
        (fun j hj ok => ⟨free j hj ok x (by simp [ends]),free j hj ok y (by simp [ends])⟩) h)
      have shr : 1/(Fintype.card A:ℝ)≤2/Fintype.card E := by
        rw [ac,Nat.cast_sub (by omega : 1≤Fintype.card E),Nat.cast_one]
        apply (div_le_div_iff₀ (by linarith) pop).mpr; linarith
      apply (measureReal_mono (Set.inter_subset_inter_left G incl) : μ.real _ ≤ _).trans
      simpa [defectCost,good,mul_comm,Set.inter_comm] using est.trans (mul_le_mul_of_nonneg_right shr measureReal_nonneg)
    · obtain ⟨xu,yv,ox,oy,diff⟩ := good
      have xy : x≠y := fun eq => diff (congrArg owner eq)
      have uv : u≠v := fun eq => diff (ox.trans ((congrArg owner eq).trans oy.symm))
      have xv : x≠v := fun eq => diff ((congrArg owner eq).trans oy.symm)
      have yu : y≠u := fun eq => diff (ox.trans (congrArg owner eq).symm)
      let A₁ := {a : E // a≠x}
      let A₂ := {a : E // a≠u ∧ a≠x ∧ a≠y}
      let B : Set (Perfect E) := {g | g.val x=y ∧ g.val u=v}
      let eq : Perfect E ≃ B × (A₂ × A₁) := ((forceEquiv x y xy).trans
        ((forceProtected x y u v uv xu xv yu yv).prodCongr (Equiv.refl A₁))).trans (Equiv.prodAssoc B A₂ A₁)
      have incl : defect owner (.inr ((x,u),(y,v)))⊆B := fun _ h =>
        ⟨h.2 (x,y) (by simp [constraints]),h.2 (u,v) (by simp [constraints])⟩
      haveI : Nonempty A₁ := ⟨⟨y,xy.symm⟩⟩
      haveI : Nonempty A₂ := ⟨⟨v,uv.symm,xv.symm,yv.symm⟩⟩
      have ac₁ : Fintype.card A₁=Fintype.card E-1 := by simp [A₁,Fintype.card_subtype_compl]
      have ac₂ : Fintype.card A₂=Fintype.card E-3 := by
        let Z : Finset E := {u,x,y}
        have eqZ : A₂ ≃ {a : E // a∉Z} := Equiv.subtypeEquivProp (by ext a; simp [A₂,Z])
        rw [Fintype.card_congr eqZ,Fintype.card_subtype_compl,Fintype.card_coe]
        simp [Z,xu.symm,yu.symm,xy]
      have ref (a b : E) (aIn : a∈ends (.inr ((x,u),(y,v)))) (bIn : b∈ends (.inr ((x,u),(y,v)))) (f : Perfect E) :
          force a b f∈G → f∈G := force_keeps_disjoint f T (fun j hj ok => ⟨free j hj ok _ aIn,free j hj ok _ bIn⟩)
      have est := forcing_probability B G eq (fun f h => ref x y (by simp [ends]) (by simp [ends]) f
        (ref u v (by simp [ends]) (by simp [ends]) _ h))
      have cost : 1/(Fintype.card (A₂ × A₁):ℝ)≤4/(Fintype.card E:ℝ)^2 := by
        rw [Fintype.card_prod,Nat.cast_mul,ac₂,ac₁,Nat.cast_sub (by omega : 3≤Fintype.card E),
          Nat.cast_sub (by omega : 1≤Fintype.card E)]
        push_cast
        apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos pop)).mpr
        nlinarith only [mul_nonneg (by linarith : 0≤(Fintype.card E:ℝ)-6) (by linarith : 0≤3*(Fintype.card E:ℝ)+2),largeR]
      have valid : admissible owner (.inr ((x,u),(y,v))) := ⟨xu,yv,ox,oy,diff⟩
      apply (measureReal_mono (Set.inter_subset_inter_left G incl) : μ.real _ ≤ _).trans
      simpa [defectCost,valid] using est.trans (mul_le_mul_of_nonneg_right cost measureReal_nonneg)
  · have empty : defect owner i=∅ := by ext f; simp [defect,good]
    simp [empty,defectCost,good]

end GTAll.Enumeration
