import PrescribedFace.Basic
import Hypercube.Small
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
namespace Hypercube.PrescribedFace
def layer (n k : ℕ) (v : Vertex (n+k)) : Vertex k := fun j => v (Fin.natAdd n j)
def unitLayer (i : Fin k) : Vertex k := fun j => decide (i = j)

theorem face_iff_layer {v : Vertex (n+k)} : v ∈ face n k ↔ layer n k v = fun _ => false := by
  rw [mem_face_coordinates]
  constructor
  · intro h; funext j; exact h _ (by simp)
  · intro h i hi
    let j : Fin k := ⟨i.val-n,by omega⟩
    have eqn : Fin.natAdd n j = i := Fin.ext (by dsimp [j]; omega)
    rw [←eqn]
    exact congrFun h j

theorem unit_seed {A : Set (Vertex (n+k))} (ha : Works r n k A) (hk : k < r) (i : Fin k) :
    ∃ v ∈ A, layer n k v = unitLayer i := by
  classical
  by_contra! h
  have inv (t : ℕ) : ∀ v ∈ infectIter (hypercube (n+k)) r (face n k ∪ A) t, layer n k v ≠ unitLayer i := by
    induction t with
    | zero =>
      intro v hv
      rcases hv with hf|hp
      · intro he
        have hh := congrFun ((face_iff_layer.mp hf).symm.trans he) i
        simp [unitLayer] at hh
      · exact h v hp
    | succ t ih =>
      intro v hv he
      rcases hv with old|born
      · exact ih v old he
      · let N := (hypercube (n+k)).neighborSet v ∩ infectIter (hypercube (n+k)) r (face n k ∪ A) t
        have sub : N ⊆ Set.range (fun j : Fin k => flip v (Fin.natAdd n j)) := by
          rintro w ⟨hw,ha⟩
          obtain ⟨q,rfl⟩ := neighbor_flip hw
          by_cases hq : n ≤ q.val
          · refine ⟨⟨q.val-n,by omega⟩,?_⟩
            exact congrArg (flip v) (Fin.ext (by dsimp; omega))
          · exfalso
            apply ih _ ha
            rw [← he]
            funext j
            have ne : Fin.natAdd n j ≠ q := by intro e; have := congrArg Fin.val e; simp at this; omega
            simp [layer,flip,ne]
        have bd := Set.ncard_le_ncard sub
        have cnt : (Set.range (fun j : Fin k => flip v (Fin.natAdd n j))).ncard ≤ k := by
          rw [← Set.image_univ]
          simpa using Set.ncard_image_le (s := Set.univ) (f := fun j : Fin k => flip v (Fin.natAdd n j))
        change r ≤ N.ncard at born
        omega
  let v : Vertex (n+k) := fun j => decide (j.val = n+i.val)
  obtain ⟨t,ht⟩ := ha.2 v
  apply inv t v ht
  funext j
  simp [layer,v,unitLayer,Fin.ext_iff,eq_comm]

theorem mandatory_boundary {A : Set (Vertex (n+k))} (ha : Works r n k A) (hk : k < r) :
    ∃ B : Finset (Vertex (n+k)), B.card = k ∧ (B : Set _) ⊆ A ∧
      ∀ v ∈ B, ∃ w ∈ face n k, (hypercube (n+k)).Adj v w := by
  classical
  choose v hv hl using unit_seed ha hk
  let B := Finset.univ.image v
  refine ⟨B,?_,?_,?_⟩
  · have inj : Function.Injective v := by
      intro i j he
      have hh := congrFun ((hl i).symm.trans ((congrArg (layer n k) he).trans (hl j))) i
      simpa [unitLayer,eq_comm] using hh
    simp [B,Finset.card_image_of_injective _ inj]
  · intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    exact hv i
  · intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    let q := Fin.natAdd n i
    have one : v i q = true := by simpa [q,layer,unitLayer] using congrFun (hl i) i
    refine ⟨flip (v i) q,face_iff_layer.mpr ?_,?_⟩
    · funext j
      by_cases hj : j = i
      · subst j; simp [q,layer,flip,one]
      · have hn : Fin.natAdd n j ≠ q := by intro e; apply hj; exact Fin.ext (by have := congrArg Fin.val e; simp [q] at this; omega)
        have eqj := congrFun (hl i) j
        simpa [layer,flip,hn,unitLayer,Ne.symm hj] using eqj
    · have h : DiffOne (v i) (flip (v i) q) := by
        refine ⟨q,by simp [flip,one],fun j hj => by simp [flip,hj]⟩
      exact ⟨fun e => h.choose_spec.1 (congrFun e _),Or.inl h⟩

end Hypercube.PrescribedFace
