import Hypercube.MarkedStructure
import Hypercube.OddAlignment
import Hypercube.OddFaceSections
import Hypercube.Rank
import Hypercube.SyncBounds

/-! Assemble the localized odd witness from the two compatible sets of sections. -/
namespace Hypercube.OddSections

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Fibres (Cube)
open EvenSections (append_adj_cases dist_append)
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem iter_add {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r K n : ℕ) (A : Set V) :
    infectIter G r (infectIter G r A K) n = infectIter G r A (K+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change infectStep G r (infectIter G r (infectIter G r A K) n) =
      infectStep G r (infectIter G r A (K+n))
    rw [ih]

/-- Every exterior target of suffix weight at most three can be reached in
a section of dimension at most 37 whose free face has suffix weight at most 34. -/
def ExteriorHasSections {n : ℕ} (M : MarkedFamily.Family n) (b : Cube n) : Prop :=
  ∀ x : Cube n, Time.dist x b ≤ 3 →
    ∃ w, 3+w ≤ 37 ∧ ∃ e : Cube w ↪ Cube n, ∃ E : Finset (Cube 3 × Cube w),
      (∀ {x y}, (hypercube w).Adj x y → (hypercube n).Adj (e x) (e y)) ∧
      x ∈ Set.range e ∧ (∀ u, Time.dist (e u) b ≤ 34) ∧
      (∀ v ∈ E, (v.1, e v.2) ∈ M.paid) ∧
      Extension.Fills 4 (Extension.Box (hypercube 3).Adj (hypercube w).Adj)
        (fun v => v.1 = Alignment.zero 3 ∨ v ∈ E)

/-- Closure with a granted face, transported to the original graph at round K. -/
private theorem exterior_by {n w K : ℕ} {A : Set (Cube (3+n))}
    (e : Cube w ↪ Cube n)
    (edge : ∀ {x y}, (hypercube w).Adj x y → (hypercube n).Adj (e x) (e y))
    (E : Finset (Cube 3 × Cube w))
    (fills : Extension.Fills 4 (Extension.Box (hypercube 3).Adj (hypercube w).Adj)
      (fun v => v.1 = Alignment.zero 3 ∨ v ∈ E))
    (face : ∀ u, Fin.append (Alignment.zero 3) (e u) ∈ infectIter (hypercube _) 4 A K)
    (paid : ∀ v ∈ E, Fin.append v.1 (e v.2) ∈ A)
    (z : Cube 3) (u : Cube w) :
    Fin.append z (e u) ∈ infectIter (hypercube _) 4 A (K+2^(3+w)) := by
  classical
  let J : Cube 3 × Cube w ≃ Cube (3+w) := Fin.appendEquiv 3 w
  let S : Set (Cube (3+w)) := J '' {v | v.1 = Alignment.zero 3 ∨ v ∈ E}
  have boxEdge {v p : Cube 3 × Cube w}
      (h : Extension.Box (hypercube 3).Adj (hypercube w).Adj v p) :
      (hypercube (3+w)).Adj (J v) (J p) := by
    rcases v with ⟨z,x⟩
    rcases p with ⟨y,u⟩
    rcases h with ⟨hz,he⟩ | ⟨he,hx⟩
    · change x = u at he
      subst u
      exact Fibres.appendAcross _ hz
    · change z = y at he
      subst y
      exact Fibres.appendWithin _ hx
  have full : Percolates (hypercube (3+w)) 4 S := by
    intro v
    obtain ⟨p,rfl⟩ := J.surjective v
    apply fills (fun p => J p ∈ Eventually (hypercube _) 4 S) _ _ p
    · intro a ns hd hc hm
      apply eventually_spread (ns.toFinset.map J.toEmbedding)
        (by simpa [List.toFinset_card_of_nodup hd] using hc)
      intro v hv
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨he,hq'⟩ := hm q (List.mem_toFinset.mp hq)
      exact ⟨boxEdge he,hq'⟩
    · intro p hp
      exact eventually_seed ⟨p,hp,rfl⟩
  let embed : Cube (3+w) ↪ Cube (3+n) :=
    ⟨fun v => Fin.append (J.symm v).1 (e (J.symm v).2),by
      intro v p eq
      obtain ⟨h₁,h₂⟩ := Fibres.appendInj eq
      exact J.symm.injective (Prod.ext h₁ (e.injective h₂))⟩
  have eval (z : Cube 3) (x : Cube w) : embed (J (z,x)) = Fin.append z (e x) := by
    change Fin.append (J.symm (J (z,x))).1 (e (J.symm (J (z,x))).2) = _
    rw [J.symm_apply_apply]
  have edges {v p} (h : (hypercube (3+w)).Adj v p) :
      (hypercube (3+n)).Adj (embed v) (embed p) := by
    obtain ⟨⟨a,x⟩,rfl⟩ := J.surjective v
    obtain ⟨⟨b,y⟩,rfl⟩ := J.surjective p
    rw [eval,eval]
    change (hypercube (3+w)).Adj (Fin.append a x) (Fin.append b y) at h
    rcases append_adj_cases h with ⟨ha,rfl⟩ | ⟨rfl,hx⟩
    · exact Fibres.appendAcross _ ha
    · exact Fibres.appendWithin _ (edge hx)
  rw [← iter_add (hypercube _) 4 K (2^(3+w)) A]
  have ht := map_infectIter embed (fun h => edges h) (T := infectIter (hypercube _) 4 A K)
    (S := S) (by
      rintro _ ⟨⟨a,x⟩,hs,rfl⟩
      rw [eval]
      rcases hs with hz | hp
      · change a = Alignment.zero 3 at hz
        exact hz.symm ▸ face x
      · exact iter_mono_time 0 K (Nat.zero_le _) (paid (a,x) hp))
    (show J (z,u) ∈ infectIter (hypercube _) 4 S (2^(3+w)) from
      Time.cube_full_by_card full ▸ Set.mem_univ _)
  rwa [eval] at ht

@[irreducible] private def exteriorDeadline : ℕ := 2^37

/-- The uniform deadline at which the ball of radius three is infected. -/
@[irreducible] def deadline : ℕ := faceDeadline 34 + exteriorDeadline

/-- Assemble the punctured face and a bounded-section marked exterior.
The exact cardinality follows from the rank lower bound once the ball of
radius three is reached. The ambient coordinates here are the exterior's. -/
theorem assemble {k t : ℕ} (R : Row k) (hk : k ≤ 12) (c : Cube k)
    (M : MarkedFamily.Family (k+t)) (b : Cube (k+t))
    (C : Chart k t c b R.helper M.helper)
    (S : ℕ → Set (Cube t)) (empty : S 0 = ∅) (single : S 1 = {Alignment.zero t})
    (reduce : HasSections S)
    (card : (∑ a, (S (R.initial a)).ncard) ≤ Budget.target (k+t))
    (even : _root_.Even (k+t))
    (faceNear : ∀ a x, x ∈ S (R.initial a) →
      Time.dist a c + Time.dist x (Alignment.zero t) ≤ 8)
    (exteriorNear : ∀ p ∈ M.paid, Time.dist (Fin.append p.1 p.2)
      (Fin.append (Alignment.zero 3) b) ≤ 8)
    (sections : ExteriorHasSections M b) :
    ∃ A : Set (Cube (3+(k+t))), A.ncard = m (hypercube (3+(k+t))) 4 ∧
      (∀ v ∈ A, Time.dist v (Fin.append (Alignment.zero 3) b) ≤ 8) ∧
      ∀ v, Time.dist v (Fin.append (Alignment.zero 3) b) ≤ 3 →
        v ∈ infectIter (hypercube _) 4 A deadline := by
  classical
  let J : Cube 3 × Cube (k+t) ≃ Cube (3+(k+t)) := Fin.appendEquiv 3 (k+t)
  let H : Cube (3+(k+t)) ↪ Cube (3+(k+t)) :=
    (J.symm.trans (((Equiv.refl _).prodCongr C.equiv.symm).trans J)).toEmbedding
  have evalH (z : Cube 3) (x : Cube (k+t)) :
      H (Fin.append z x) = Fin.append z (C.equiv.symm x) := by
    change H (J (z,x)) = _
    simp [H]
    rfl
  have edges {v w} (h : (hypercube (3+(k+t))).Adj v w) : (hypercube _).Adj (H v) (H w) := by
    obtain ⟨⟨z,x⟩,rfl⟩ := J.surjective v
    obtain ⟨⟨z',x'⟩,rfl⟩ := J.surjective w
    change (hypercube _).Adj (Fin.append z x) (Fin.append z' x') at h
    change (hypercube _).Adj (H (Fin.append z x)) (H (Fin.append z' x'))
    rw [evalH,evalH]
    rcases append_adj_cases h with ⟨hz,rfl⟩ | ⟨rfl,hx⟩
    · exact Fibres.appendAcross _ hz
    · exact Fibres.appendWithin _ (C.back hx)
  let F₀ := Fibres.cubeFrame (Alignment.zero 3) k t
  let F : Fibres.Frame k t (hypercube (3+(k+t))) :=
    ⟨F₀.site.trans H,fun h => edges (F₀.across h),fun h => edges (F₀.within h)⟩
  have faceEval (a : Cube k) (x : Cube t) :
      F.site (a,x) = Fin.append (Alignment.zero 3) (C.equiv.symm (Fin.append a x)) :=
    evalH _ _
  let inside := Fibres.layout F S (Fibres.puncture R.initial R.root)
  let A := inside ∪ J '' (M.paid : Set _)
  have pay (p : Cube 3 × Cube (k+t)) (hp : p ∈ M.paid) : J p ∈ A := Or.inr ⟨p,hp,rfl⟩
  have hcard : A.ncard ≤ Budget.target (3+(k+t)) := by
    have hc := Fibres.puncture_cost F S empty _ single R.initial R.root R.one
    rw [Fibres.layout_cost F S R.initial] at hc
    have hinside : inside.ncard ≤ Budget.target (k+t) - 1 := by
      change (Fibres.layout F S (Fibres.puncture R.initial R.root)).ncard ≤ _
      omega
    have hout : (J '' (M.paid : Set _)).ncard ≤ Budget.marked (k+t) := by
      exact (Set.ncard_image_le (Set.toFinite _)).trans (by simpa using M.cost)
    obtain ⟨q,hq⟩ := even
    have hq' : k+t = 2*q := by omega
    calc
      A.ncard ≤ Budget.target (k+t) - 1 + Budget.marked (k+t) :=
        (Set.ncard_union_le _ _).trans (Nat.add_le_add hinside hout)
      _ = Budget.target (3+(k+t)) := by rw [hq', Budget.glue_cost, Nat.add_comm]
  have hlocal : ∀ v ∈ A, Time.dist v (Fin.append (Alignment.zero 3) b) ≤ 8 := by
    intro v hv
    rcases hv with hi | ⟨p,hp,rfl⟩
    · obtain ⟨a,x,hx,rfl⟩ := hi
      have ha : a ≠ R.root := by
        intro he
        simp [Fibres.puncture,he,empty] at hx
      have hx' := faceNear a x (by simpa [Fibres.puncture,ha] using hx)
      rw [faceEval,dist_append,← C.isometric, C.equiv.apply_symm_apply, C.center_eq,dist_append]
      simpa [Time.dist] using hx'
    · exact exteriorNear p hp
  let K := faceDeadline 34
  have face (x : Cube (k+t)) (hx : Time.dist x b ≤ 34) :
      Fin.append (Alignment.zero 3) x ∈ infectIter (hypercube _) 4 A K := by
    let B : Cube k × Cube t ≃ Cube (k+t) := Fin.appendEquiv k t
    let proj (j : Fin 4) := (B.symm (C.equiv (M.helper j))).2
    have near : ∀ j, Time.dist (proj j) (Alignment.zero t) ≤ 8 := by
      intro j
      have h := exteriorNear _ (M.placed j)
      rw [dist_append,← C.isometric (M.helper j) b,C.center_eq,← B.apply_symm_apply (C.equiv (M.helper j))] at h
      change Time.dist (M.outer j) (Alignment.zero 3) +
        Time.dist (Fin.append (B.symm (C.equiv (M.helper j))).1 (proj j))
          (Fin.append c (Alignment.zero t)) ≤ 8 at h
      rw [dist_append] at h
      omega
    obtain ⟨⟨a,u⟩,hu⟩ := B.surjective (C.equiv x)
    change Fin.append a u = C.equiv x at hu
    have hxu : Time.dist u (Alignment.zero t) ≤ 34 := by
      rw [← C.isometric, C.center_eq,← hu,dist_append] at hx
      omega
    have ht := face_by (A := A) R hk F S reduce H (fun h => edges h) (fun _ _ => rfl)
      (by
        intro p hp y hy
        exact Or.inl ⟨p,y,by simpa [Fibres.puncture,hp] using hy,rfl⟩)
      proj near (by
        intro p hp
        obtain ⟨j,s,hs⟩ := C.hits p hp
        have hps : proj j = s := by
          change (B.symm (C.equiv (M.helper j))).2 = s
          rw [hs]
          exact congrArg Prod.snd (B.symm_apply_apply (p,s))
        refine ⟨j,M.outer j,M.single j,?_⟩
        rw [evalH,hps,← hs,C.equiv.symm_apply_apply]
        exact pay _ (M.placed j)) a hxu
    rwa [faceEval,hu,C.equiv.symm_apply_apply] at ht
  have ball (v : Cube (3+(k+t))) (hv : Time.dist v (Fin.append (Alignment.zero 3) b) ≤ 3) :
      v ∈ infectIter (hypercube _) 4 A (K+exteriorDeadline) := by
    obtain ⟨⟨z,x⟩,rfl⟩ := J.surjective v
    change Time.dist (Fin.append z x) (Fin.append (Alignment.zero 3) b) ≤ 3 at hv
    rw [dist_append] at hv
    obtain ⟨w,hw,e,E,edge,⟨u,rfl⟩,hface,hpaid,fill⟩ := sections x (by omega)
    have htime : 2^(3+w) ≤ exteriorDeadline := by
      rw [exteriorDeadline]
      exact Nat.pow_le_pow_right (by decide) hw
    exact iter_mono_time _ _ (Nat.add_le_add_left htime K)
      (exterior_by e (fun h => edge h) E fill (fun y => face _ (hface y))
        (fun p hp => pay _ (hpaid p hp)) z u)
  have full := Time.full_after_ball_three (K := K+exteriorDeadline) (A := A)
    (o := Fin.append (Alignment.zero 3) b) ball
  have perc : Percolates (hypercube _) 4 A := by
    intro v
    refine ⟨K+exteriorDeadline+((3+(k+t))-3), ?_⟩
    rw [full]
    exact Set.mem_univ _
  have budget := rank_lower (3+(k+t))
  refine ⟨A,le_antisymm (hcard.trans budget) (minimum_le perc),hlocal,?_⟩
  rw [deadline]
  exact ball

end
end Hypercube.OddSections
