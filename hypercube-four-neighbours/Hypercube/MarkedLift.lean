import Hypercube.MarkedTransport

namespace Hypercube.MarkedFamily
open Extension

private theorem mapFills {V W} {r : Nat} {g : Rel V} {h : Rel W} {S : V → Prop} {T : W → Prop}
    (e : V ≃ W) (fill : Fills r g S) (edge : ∀ a b, g a b → h (e a) (e b))
    (start : ∀ a, S a → T (e a)) : Fills r h T := by
  intro P hc hs w
  obtain ⟨v,rfl⟩ := e.surjective w
  apply fill (P ∘ e) (closed_map hc e e.injective edge) _ v
  exact fun a ha => hs _ (start a ha)

private noncomputable def oldEquiv (m : Nat) :
    Z × Inner m ≃ Cube 3 × Cube (2*m) := (wordEquiv 3).prodCongr (innerEquiv m)

private def rearrange {X} : Y × (Z × X) ≃ Z × (X × Y) where
  toFun p := (p.2.1,p.2.2,p.1)
  invFun p := (p.2.2,p.1,p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def newEquiv (m : Nat) :
    Y × (Z × Inner m) ≃ Cube 3 × Cube (2*m+8) :=
  rearrange.trans ((wordEquiv 3).prodCongr
    (((innerEquiv m).prodCongr (wordEquiv 8)).trans (Fin.appendEquiv (2*m) 8)))

private theorem oldEdge {m} (v w : Z × Inner m)
    (h : Box (adj 3) (adj (2*m)) (oldEquiv m v) (oldEquiv m w)) : Box gz flipRel v w := by
  rcases h with ⟨hz,hx⟩|⟨hz,hx⟩
  · exact Or.inl ⟨outer_edge hz,(innerEquiv m).injective hx⟩
  · exact Or.inr ⟨(wordEquiv 3).injective hz,inner_edge.mpr hx⟩

private theorem newEdge {m} (v w : Y × (Z × Inner m))
    (h : Box gy (Box gz flipRel) v w) : Box (adj 3) (adj (2*m+8)) (newEquiv m v) (newEquiv m w) := by
  rcases v with ⟨y,z,s⟩
  rcases w with ⟨b,c,t⟩
  rcases h with ⟨hy,hp⟩|⟨hy,⟨hz,hst⟩|⟨hz,hst⟩⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    exact Or.inr ⟨rfl,appendWithin _ (word_edge hy)⟩
  · dsimp at hy hz hst
    subst b; subst t
    exact Or.inl ⟨word_edge hz,rfl⟩
  · dsimp at hy hz hst
    subst b; subst c
    exact Or.inr ⟨rfl,appendAcross _ (inner_edge.mp hst)⟩

abbrev ExtensionStep (m : Nat) := ∀ old : Finset (Z × Inner m),
  Fills 4 (Box gz flipRel) (fun v => v.1 = 0 ∨ v ∈ old) →
    ∃ S : Finset (Y × (Z × Inner m)),
      S.card = old.card + 6*(2*m)+39 ∧
      (∀ v, v.2.1 ∈ ([0,1,2,4] : List Z) → (v ∈ S ↔ v.1 = 0 ∧ v.2 ∈ old)) ∧
      Fills 4 (Box gy (Box gz flipRel)) (fun v => v.2.1 = 0 ∨ v ∈ S)

theorem liftFamily (m : Nat) (hm : 4 ≤ 2*m) (F : Family (2*m)) (step : ExtensionStep m) :
    Nonempty (Family (2*m+8)) := by
  classical
  let e := oldEquiv m
  let f := newEquiv m
  let old := F.paid.map e.symm.toEmbedding
  have memOld (v) : v ∈ old ↔ e v ∈ F.paid := by simp [old]
  have base : Fills 4 (Box gz flipRel) (fun v => v.1 = 0 ∨ v ∈ old) := by
    apply mapFills e.symm F.fills
    · intro a b h
      apply oldEdge
      simpa only [← show e = oldEquiv m from rfl, Equiv.apply_symm_apply] using h
    · intro a ha
      rcases ha with hz|hh
      · left
        apply (wordEquiv 3).injective
        change wordEquiv 3 ((wordEquiv 3).symm a.1) = wordEquiv 3 0
        rw [Equiv.apply_symm_apply, word_zero]
        exact hz
      · exact Or.inr ((memOld _).mpr (by simpa using hh))
  obtain ⟨S,hc,hs,hfill⟩ := step old base
  let paid := S.map f.toEmbedding
  have memNew (v) : f v ∈ paid ↔ v ∈ S := by simp [paid]
  let H (i : Fin 4) := Fin.append (F.helper i) (zeroCube : Cube 8)
  have f_apply (y z s) :
      f (y,z,s) = (wordEquiv 3 z, Fin.append (innerEquiv m s) (wordEquiv 8 y)) := rfl
  refine ⟨⟨paid, ?_, ?_, F.outer, H, ?_, F.single, ?_, ?_, ?_, ?_⟩⟩
  · rw [Budget.marked_step]
    have hc' : S.card = F.paid.card + 6*(2*m)+39 := by simpa [old] using hc
    simpa [paid,hc'] using Nat.add_le_add_right (Nat.add_le_add_right F.cost (6*(2*m))) 39
  · apply mapFills f hfill newEdge
    rintro ⟨y,z,s⟩ (hz|hv)
    · left; change wordEquiv 3 z = zeroCube; change z = 0 at hz; subst z; exact word_zero 3
    · exact Or.inr ((memNew _).mpr hv)
  · intro i
    let z := (wordEquiv 3).symm (F.outer i)
    let s := (innerEquiv m).symm (F.helper i)
    have hz : wordEquiv 3 z = F.outer i := Equiv.apply_symm_apply _ _
    have ht : innerEquiv m s = F.helper i := Equiv.apply_symm_apply _ _
    have hspec := outer_special (x := z) (Or.inr (by rw [hz]; exact F.single i))
    have mem : (0,z,s) ∈ S := (hs _ hspec).mpr ⟨rfl,(memOld _).mpr (by
      change (wordEquiv 3 z, innerEquiv m s) ∈ F.paid
      simpa [hz,ht] using F.placed i)⟩
    simpa only [f_apply,hz,ht,word_zero,H] using (memNew _).mpr mem
  · intro i j hj
    let q : Fin (2*m) := ⟨j.val, by omega⟩
    change Fin.append (F.helper i) zeroCube (Fin.castAdd 8 q) = _
    rw [Fin.append_left]
    exact F.low i q hj
  · intro i j _ hj
    let q : Fin 8 := ⟨j.val-(2*m),by omega⟩
    have he : j = Fin.natAdd (2*m) q := Fin.ext (by change j.val = 2*m + (j.val-2*m); omega)
    rw [he]
    exact Fin.append_right _ _ _
  · intro v hv hadj
    obtain ⟨⟨y,z,s⟩,rfl⟩ := f.surjective v
    change adj 3 zeroCube (wordEquiv 3 z) at hadj
    have hsites := (hs (y,z,s) (outer_special (Or.inr hadj))).mp ((memNew _).mp hv)
    obtain ⟨rfl,hold⟩ := hsites
    obtain ⟨i,hi⟩ := F.only _ ((memOld _).mp hold) hadj
    obtain ⟨hz,hx⟩ := Prod.mk.inj (show (wordEquiv 3 z,innerEquiv m s) = _ from hi)
    exact ⟨i,by simp only [f_apply,H,hz,hx,word_zero]⟩
  · intro v hv he
    obtain ⟨⟨y,z,s⟩,rfl⟩ := f.surjective v
    change wordEquiv 3 z = zeroCube at he
    have hold := ((hs (y,z,s) (outer_special (Or.inl he))).mp ((memNew _).mp hv)).2
    exact F.outside _ ((memOld _).mp hold) he

end Hypercube.MarkedFamily
