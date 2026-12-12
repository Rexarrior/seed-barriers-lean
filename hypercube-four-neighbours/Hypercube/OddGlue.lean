import Hypercube.Alignment
import Hypercube.Fibres
import Hypercube.FibreGeometry
import Hypercube.MarkedStructure
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

namespace Hypercube.OddGlue
open Fibres (Cube Frame)
private def appendE (k t : ℕ) : Cube k × Cube t ≃ Cube (k+t) where
  toFun p := Fin.append p.1 p.2
  invFun v := (fun i => v (Fin.castAdd t i),fun j => v (Fin.natAdd k j))
  left_inv p := by ext <;> simp
  right_inv v := by
    funext j
    exact Fin.addCases (fun _ => by simp) (fun _ => by simp) j

private def frame (e : Cube (k+t) ≃ Cube (k+t))
    (back : ∀ {x y}, (hypercube _).Adj x y → (hypercube _).Adj (e.symm x) (e.symm y)) :
    Frame k t (hypercube (3+(k+t))) where
  site := ⟨fun p => Fin.append (Alignment.zero 3) (e.symm (appendE k t p)), by
    intro p q eq
    exact (appendE k t).injective (e.symm.injective (Fibres.appendInj eq).2)⟩
  across h := Fibres.appendWithin _ (back (Fibres.appendAcross _ h))
  within h := Fibres.appendWithin _ (back (Fibres.appendWithin _ h))

/-- The four marked seeds both complete the punctured face and start the
relative construction once the face is full. All costs count actual vertices
of the original OMA hypercube. -/
theorem combine {k t : ℕ} (h4 : 4 ≤ k) (h12 : k ≤ 12) (hn : k = 4 ∨ 12 ≤ k+t)
    (M : MarkedFamily.Family (k+t))
    (S : ℕ → Set (Cube t)) (empty : S 0 = ∅) (s : Cube t) (single : S 1 = {s})
    (nested : ∀ i j, i ≤ j → j < 4 → S i ⊆ S j)
    (perc : ∀ j ≤ 4, Percolates (hypercube t) j (S j))
    (initial : Cube k → ℕ) (bounded : ∀ a, initial a ≤ 4)
    (root : Cube k) (one : initial root = 1)
    (helpers : Cube k → Prop) (q : Fin k → Fin k) (inj : Function.Injective q)
    (shape : ∀ a, helpers a → ∃ j : Fin 4, ∀ i,
      xor (a i) (root i) = decide (j.val = (q i).val))
    (cert : ∀ a, Fibres.Derives k (Fibres.puncture initial root) helpers a 4)
    (cost : (∑ a, (S (initial a)).ncard) ≤ Budget.target (k+t)) :
    m (hypercube (3+(k+t))) 4 ≤ Budget.target (k+t) - 1 + Budget.marked (k+t) := by
  classical
  obtain ⟨e,back,hit⟩ := Alignment.chart h4 h12 hn M.helper M.low
    M.zeros q inj root helpers shape
  let F := frame e back
  let J := appendE 3 (k+t)
  let B := Fibres.layout F S (Fibres.puncture initial root)
  let A := B ∪ (J '' (M.paid : Set _))
  have fromPaid (p : Cube 3 × Cube (k+t)) (hp : p ∈ M.paid) : J p ∈ A :=
    Or.inr ⟨p,hp,rfl⟩
  have full : ∀ a, Fibres.Full (A := A) F a := by
    apply Fibres.punctured_face F S empty nested perc initial bounded root _ helpers _ cert
    · intro a ha x hx
      exact Or.inl ⟨a,x,by simpa [Fibres.puncture,ha] using hx,rfl⟩
    · intro a ha
      obtain ⟨j,u,hu⟩ := hit a ha
      have hh : e.symm (Fin.append a u) = M.helper j := by rw [← hu, e.symm_apply_apply]
      refine ⟨u,J (M.outer j,M.helper j),?_,eventually_seed (fromPaid _ (M.placed j)),?_⟩
      · change (hypercube _).Adj (Fin.append _ (e.symm (Fin.append a u))) (Fin.append _ _)
        rw [hh]
        exact Fibres.appendAcross _ (M.single j)
      · intro p he
        exact (M.single j).ne (Fibres.appendInj he).1.symm
  let P (p : Cube 3 × Cube (k+t)) := J p ∈ Eventually (hypercube _) 4 A
  have pc : Extension.Closed 4 (Extension.Box (MarkedFamily.adj 3) (MarkedFamily.adj (k+t))) P := by
    intro p ns hd hc hm
    let T := ns.toFinset.map J.toEmbedding
    apply eventually_spread T (by simpa [T,List.toFinset_card_of_nodup hd] using hc)
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨ha,hv'⟩ := hm v (List.mem_toFinset.mp hv)
    refine ⟨?_,hv'⟩
    rcases p with ⟨z,x⟩
    rcases v with ⟨b,y⟩
    rcases ha with ⟨hz,hx⟩|⟨hz,hx⟩
    · change x = y at hx
      subst y; exact Fibres.appendAcross _ hz
    · change z = b at hz
      subst b; exact Fibres.appendWithin _ hx
  have all := M.fills P pc (by
    rintro ⟨z,x⟩ (hz|hm)
    · change z = Alignment.zero 3 at hz
      subst z
      obtain ⟨⟨a,u⟩,hp⟩ := (appendE k t).surjective (e x)
      have hh := full a u
      change J (Alignment.zero 3,e.symm (appendE k t (a,u))) ∈ Eventually (hypercube (3+(k+t))) 4 A at hh
      rwa [hp,e.symm_apply_apply] at hh
    · exact eventually_seed (fromPaid _ hm))
  have works : Percolates (hypercube (3+(k+t))) 4 A := by
    intro v
    obtain ⟨p,rfl⟩ := J.surjective v
    exact all p
  apply (minimum_le works).trans
  have baseCard := Fibres.puncture_cost F S empty s single initial root one
  rw [Fibres.layout_cost F S initial] at baseCard
  have cb : B.ncard ≤ Budget.target (k+t)-1 := by dsimp [B]; omega
  have cm : (J '' (M.paid : Set _)).ncard ≤ Budget.marked (k+t) := by
    exact (Set.ncard_image_le (Set.toFinite _)).trans (by simpa using M.cost)
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add cb cm)
end Hypercube.OddGlue
