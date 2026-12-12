import Hypercube.EvenSections

/-! Bounded coordinate sections for the punctured face of the odd construction. -/
namespace Hypercube.OddSections

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Fibres (Cube)
open EvenSections (append_adj_cases)
noncomputable section

set_option maxRecDepth 2048
set_option maxHeartbeats 150000

/-- Synchronous rounds are preserved by injective maps which preserve edges
and send every source seed to a target seed. -/
theorem map_infectIter {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {r : ℕ} {S : Set V} {T : Set W}
    (f : V ↪ W) (edge : ∀ {x y}, G.Adj x y → H.Adj (f x) (f y))
    (seed : ∀ x ∈ S, f x ∈ T) {n : ℕ} {v : V}
    (hv : v ∈ infectIter G r S n) : f v ∈ infectIter H r T n := by
  exact EvenSections.iter_image f (fun h => edge h)
    (by rintro _ ⟨x,hx,rfl⟩; exact seed x hx) r n ⟨v,hv,rfl⟩

/-- The round at the number of vertices already contains the eventual closure. -/
theorem eventually_by_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r : ℕ} {S : Set V} {v : V} (hv : v ∈ Eventually G r S) :
    v ∈ infectIter G r S (Fintype.card V) := by
  let B := infectIter G r S
  by_cases fixed : ∃ n < Fintype.card V, B n = B (n+1)
  · obtain ⟨n, hn, he⟩ := fixed
    have stays (k : ℕ) : B (n+k) = B n := by
      induction k with
      | zero => simp
      | succ k ih =>
        change infectStep G r (B (n+k)) = B n
        rw [ih]
        exact he.symm
    obtain ⟨t, ht⟩ := hv
    have hvn : v ∈ B n := by
      rw [← stays t]
      exact iter_mono_time t (n+t) (by omega) ht
    exact iter_mono_time n _ hn.le hvn
  · have card (n : ℕ) (hn : n ≤ Fintype.card V) : n ≤ (B n).ncard := by
      induction n with
      | zero => omega
      | succ n ih =>
        have ss : B n ⊂ B (n+1) :=
          (iter_mono_time n (n+1) (by omega)).ssubset_of_ne (fun he => fixed ⟨n,by omega,he⟩)
        have hcard := Set.ncard_lt_ncard ss (Set.toFinite _)
        have := ih (by omega)
        omega
    by_contra hn
    have ss : B (Fintype.card V) ⊂ Set.univ :=
      Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun h => hn (show v ∈ B (Fintype.card V) from h ▸ Set.mem_univ v)⟩
    have hcard := Set.ncard_lt_ncard ss (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hcard
    exact (not_lt_of_ge (card _ le_rfl)) hcard

/-- An outer layout with its distinguished level-one deletion and four
helper addresses. The suffix of each helper is independent of the address. -/
structure Row (k : ℕ) where
  initial : Cube k → ℕ
  root : Cube k
  one : initial root = 1
  bounded : ∀ a, initial a ≤ 4
  helper : Cube k → Prop
  certificate : ∀ a, Fibres.Derives k (Fibres.puncture initial root) helper a 4

/-- The translated face seeds are precisely the intact seeds with the
zero-suffix level-one point removed. -/
theorem puncture_zero {k t : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    (R : Row k) (F : Fibres.Frame k t G) (S : ℕ → Set (Cube t))
    (empty : S 0 = ∅) (single : S 1 = {Alignment.zero t}) :
    Fibres.layout F S (Fibres.puncture R.initial R.root) =
      Fibres.layout F S R.initial \ {F.site (R.root, Alignment.zero t)} :=
  Fibres.puncture_layout F S empty _ single R.initial R.root R.one

/-- Fix the unused suffix coordinates and retain all marked helpers. The
punctured certificate runs on the smaller cube and its round bound transfers
to the original process. -/
theorem face_section {k t b : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A : Set V} (R : Row k) (F : Fibres.Frame k t G) (S : ℕ → Set (Cube b))
    (empty : S 0 = ∅) (nested : ∀ i j, i ≤ j → j < 4 → S i ⊆ S j)
    (perc : ∀ j ≤ 4, Percolates (hypercube b) j (S j))
    (site : Cube (3+(k+t)) ↪ V)
    (site_edge : ∀ {x y}, (hypercube _).Adj x y → G.Adj (site x) (site y))
    (site_face : ∀ a x, site (Fin.append (Alignment.zero 3) (Fin.append a x)) = F.site (a,x))
    (sectionMap : Cube b ↪ Cube t)
    (section_edge : ∀ {x y}, (hypercube _).Adj x y → (hypercube _).Adj (sectionMap x) (sectionMap y))
    (placed : ∀ a ≠ R.root, ∀ x ∈ S (R.initial a), F.site (a,sectionMap x) ∈ A)
    (helpers : ∀ a, R.helper a → ∃ z x, (hypercube 3).Adj (Alignment.zero 3) z ∧
      site (Fin.append z (Fin.append a (sectionMap x))) ∈ A)
    (a : Cube k) (x : Cube b) :
    F.site (a,sectionMap x) ∈ infectIter G 4 A (2^(3+(k+b))) := by
  let J : Cube 3 × Cube (k+b) ≃ Cube (3+(k+b)) := Fin.appendEquiv 3 (k+b)
  let K : Cube k × Cube b ≃ Cube (k+b) := Fin.appendEquiv k b
  let E : Cube (3+(k+b)) ↪ Cube (3+(k+t)) :=
    ⟨fun v => Fin.append (J.symm v).1
      (Fin.append (K.symm (J.symm v).2).1 (sectionMap (K.symm (J.symm v).2).2)), by
      intro v w h
      have ho := Fibres.appendInj h
      have hi := Fibres.appendInj ho.2
      exact J.symm.injective (Prod.ext ho.1 (K.symm.injective
        (Prod.ext hi.1 (sectionMap.injective hi.2))))⟩
  have E_apply (z : Cube 3) (a : Cube k) (x : Cube b) :
      E (Fin.append z (Fin.append a x)) = Fin.append z (Fin.append a (sectionMap x)) := by
    change E (J (z,K (a,x))) = _
    change Fin.append (J.symm (J (z,K (a,x)))).1
      (Fin.append (K.symm (J.symm (J (z,K (a,x)))).2).1
        (sectionMap (K.symm (J.symm (J (z,K (a,x)))).2).2)) = _
    simp
  have E_edge {v w} (h : (hypercube (3+(k+b))).Adj v w) : (hypercube _).Adj (E v) (E w) := by
    obtain ⟨⟨z,u⟩,rfl⟩ := J.surjective v
    obtain ⟨⟨z',u'⟩,rfl⟩ := J.surjective w
    obtain ⟨⟨p,s⟩,rfl⟩ := K.surjective u
    obtain ⟨⟨p',s'⟩,rfl⟩ := K.surjective u'
    change (hypercube _).Adj (E (Fin.append z (Fin.append p s))) (E (Fin.append z' (Fin.append p' s')))
    rw [E_apply, E_apply]
    have h' : (hypercube _).Adj (Fin.append z (Fin.append p s)) (Fin.append z' (Fin.append p' s')) := h
    rcases append_adj_cases h' with ⟨hz, hu⟩ | ⟨rfl, hu⟩
    · obtain ⟨rfl,rfl⟩ := Fibres.appendInj hu
      exact Fibres.appendAcross _ hz
    · apply Fibres.appendWithin
      rcases append_adj_cases hu with ⟨hp,rfl⟩ | ⟨rfl,hs⟩
      · exact Fibres.appendAcross _ hp
      · exact Fibres.appendWithin _ (section_edge hs)
  let small : Set (Cube (3+(k+b))) := (E.trans site) ⁻¹' A
  let F' := Fibres.cubeFrame (Alignment.zero 3) k b
  have live : Eventually (hypercube _) 4 small (F'.site (a,x)) := by
    apply Fibres.punctured_face F' S empty nested perc
      R.initial R.bounded R.root _ R.helper _ R.certificate a x
    · intro p hp s hs
      change site (E (Fin.append (Alignment.zero 3) (Fin.append p s))) ∈ A
      rw [E_apply, site_face]
      exact placed p hp s hs
    · intro p hp
      obtain ⟨z,s,hz,hseed⟩ := helpers p hp
      apply Fibres.outer_helper hz p s
      change site (E (Fin.append z (Fin.append p s))) ∈ A
      rwa [E_apply]
  have h := map_infectIter (E.trans site) (fun h => site_edge (E_edge h))
    (fun _ hx => hx) (eventually_by_card live)
  change site (E (Fin.append (Alignment.zero 3) (Fin.append a x))) ∈
    infectIter G 4 A (Fintype.card (Cube (3+(k+b)))) at h
  rw [E_apply, site_face] at h
  simpa [Cube] using h

/-- The suffix family can be restricted simultaneously to any prescribed
finite list of suffixes. Its retained dimension is controlled by their weights. -/
def HasSections {t : ℕ} (S : ℕ → Set (Cube t)) : Prop :=
  ∀ T : List (Cube t), ∃ b,
    b ≤ 6 + 12 * (T.map (fun x => Time.dist x (Alignment.zero t))).sum ∧
    ∃ B : ℕ → Set (Cube b), B 0 = ∅ ∧
    (∀ i j, i ≤ j → j < 4 → B i ⊆ B j) ∧
    (∀ j ≤ 4, Percolates (hypercube b) j (B j)) ∧
    ∃ e : Cube b ↪ Cube t,
      (∀ {x y}, (hypercube b).Adj x y → (hypercube t).Adj (e x) (e y)) ∧
      e (Alignment.zero b) = Alignment.zero t ∧
      (∀ x ∈ T, x ∈ Set.range e) ∧
      (∀ j ≤ 4, e '' B j ⊆ S j)

/-- The three exterior bits are counted along with the retained face coordinates. -/
@[irreducible] def faceDimension (L : ℕ) : ℕ := 21 + 12 * (L+32)

@[irreducible] def faceDeadline (L : ℕ) : ℕ := 2^faceDimension L

/-- The target and the four helper projections all belong to one bounded
section. Dropping every other recursive block fixes it at its common centre. -/
theorem face_by {k t L : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A : Set V} (R : Row k) (hk : k ≤ 12) (F : Fibres.Frame k t G)
    (S : ℕ → Set (Cube t)) (reduce : HasSections S)
    (site : Cube (3+(k+t)) ↪ V)
    (site_edge : ∀ {x y}, (hypercube _).Adj x y → G.Adj (site x) (site y))
    (site_face : ∀ a x, site (Fin.append (Alignment.zero 3) (Fin.append a x)) = F.site (a,x))
    (placed : ∀ a ≠ R.root, ∀ x ∈ S (R.initial a), F.site (a,x) ∈ A)
    (projection : Fin 4 → Cube t)
    (projectionNear : ∀ j, Time.dist (projection j) (Alignment.zero t) ≤ 8)
    (helpers : ∀ a, R.helper a → ∃ j z, (hypercube 3).Adj (Alignment.zero 3) z ∧
      site (Fin.append z (Fin.append a (projection j))) ∈ A)
    (a : Cube k) {x : Cube t} (hx : Time.dist x (Alignment.zero t) ≤ L) :
    F.site (a,x) ∈ infectIter G 4 A (faceDeadline L) := by
  let T := [x, projection 0, projection 1, projection 2, projection 3]
  obtain ⟨b,hb,B,empty,nested,perc,e,edge,_,within,seeds⟩ := reduce T
  have bound : 3+(k+b) ≤ faceDimension L := by
    rw [faceDimension]
    have h0 := projectionNear 0
    have h1 := projectionNear 1
    have h2 := projectionNear 2
    have h3 := projectionNear 3
    simp [T] at hb
    omega
  have includes (j : Fin 4) : projection j ∈ T := by
    fin_cases j <;> simp [T]
  obtain ⟨u, rfl⟩ := within x (by simp [T])
  have small := face_section (A := A) R F B empty nested perc site site_edge site_face e
    (fun h => edge h) (by
      intro p hp v hv
      exact placed p hp _ (seeds _ (R.bounded p) ⟨v,hv,rfl⟩))
    (by
      intro p hp
      obtain ⟨j,z,hz,hseed⟩ := helpers p hp
      obtain ⟨v,hv⟩ := within _ (includes j)
      exact ⟨z,v,hz,hv.symm ▸ hseed⟩) a u
  have htime : 2^(3+(k+b)) ≤ faceDeadline L := by
    rw [faceDeadline]
    exact Nat.pow_le_pow_right (n := 2) (by decide) bound
  exact iter_mono_time _ _ htime small

end
end Hypercube.OddSections
