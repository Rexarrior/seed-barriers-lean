import PrescribedFace.Layers
import Hypercube.Extension
import Hypercube.FibreGeometry
namespace Hypercube.PrescribedFace
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Extension

theorem fills_iff_percolates {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ} {S : Set V} :
    Fills r G.Adj (· ∈ S) ↔ Percolates G r S := by
  classical
  constructor
  · intro f
    apply f (Eventually G r S) _ (fun _ h => eventually_seed h)
    intro v xs hd hc h
    apply eventually_spread xs.toFinset (by rwa [List.toFinset_card_of_nodup hd])
    exact fun w hw => h w (List.mem_toFinset.mp hw)
  · intro h P hc hs v
    obtain ⟨t,ht⟩ := h v
    induction t generalizing v with
    | zero => exact hs v ht
    | succ t ih =>
      rcases ht with old|born
      · exact ih v old
      · let N := (G.neighborSet v ∩ infectIter G r S t).toFinset
        apply hc v N.toList N.nodup_toList (by rw [Finset.length_toList]; exact (Set.ncard_eq_toFinset_card' (G.neighborSet v ∩ infectIter G r S t) ▸ born : r ≤ N.card))
        intro w hw
        obtain ⟨ha,hi⟩ := Set.mem_toFinset.mp (Finset.mem_toList.mp hw)
        exact ⟨ha,ih w hi⟩

theorem map_fills {V W : Type*} {r : ℕ} {g : Rel V} {h : Rel W} {S : V → Prop} {T : W → Prop}
    (e : V ≃ W) (edges : ∀ v w, g v w → h (e v) (e w)) (seeds : ∀ v, S v → T (e v))
    (hf : Fills r g S) : Fills r h T := by
  intro P hc hs w
  obtain ⟨v,rfl⟩ := e.surjective w
  exact hf _ (closed_map hc e e.injective edges) (fun u hu => hs _ (seeds u hu)) v

abbrev cubeAdj (n : ℕ) := (hypercube n).Adj
abbrev zeroV (d : ℕ) : Vertex d := fun _ => false
abbrev prodAdj (n k : ℕ) := Box (cubeAdj n) (cubeAdj k)
noncomputable def join (n k : ℕ) : Vertex n × Vertex k ≃ Vertex (n+k) := Fin.appendEquiv n k

theorem join_edge {a b : Vertex n × Vertex k} :
    prodAdj n k a b ↔ cubeAdj (n+k) (join n k a) (join n k b) := by
  obtain ⟨x,z⟩ := a
  obtain ⟨y,w⟩ := b
  constructor
  · rintro (⟨h,rfl⟩|⟨rfl,h⟩)
    · exact Fibres.appendAcross _ h
    · exact Fibres.appendWithin _ h
  · intro h
    obtain ⟨i,hi,rest⟩ : DiffOne (Fin.append x z) (Fin.append y w) := by
      rcases h.2 with he | ⟨i,hi,hr⟩
      · exact he
      · exact ⟨i,hi.symm,fun j hj => (hr j hj).symm⟩
    revert hi rest
    refine Fin.addCases (fun q hi hr => ?_) (fun q hi hr => ?_) i
    · have hq : x q ≠ y q := by simpa using hi
      have hh : DiffOne x y := ⟨q,hq,fun j hj => by simpa using hr (Fin.castAdd k j) (by simpa using hj)⟩
      exact Or.inl ⟨⟨fun e => hq (congrFun e q),Or.inl hh⟩,funext fun j => by simpa using hr (Fin.natAdd n j) (by intro e; have := congrArg Fin.val e; simp at this; omega)⟩
    · have hq : z q ≠ w q := by simpa using hi
      have hh : DiffOne z w := ⟨q,hq,fun j hj => by simpa using hr (Fin.natAdd n j) (by simpa using hj)⟩
      exact Or.inr ⟨funext (fun j => by simpa using hr (Fin.castAdd k j) (by intro e; have := congrArg Fin.val e; simp at this; omega)),⟨fun e => hq (congrFun e q),Or.inl hh⟩⟩

theorem join_face (u : Vertex n × Vertex k) : join n k u ∈ face n k ↔ u.2 = zeroV k := by
  rw [face_iff_layer]
  have e : layer n k (join n k u) = u.2 := by funext i; simp [layer,join,Fin.appendEquiv]
  rw [e]

def ProductWorks (r n k : ℕ) (S : Finset (Vertex n × Vertex k)) : Prop :=
  Fills r (prodAdj n k) (fun u => u.2 = zeroV k ∨ u ∈ S)

theorem product_upper {S : Finset (Vertex n × Vertex k)} (hf : ProductWorks r n k S) :
    H r n k ≤ S.card := by
  classical
  let T := S.map (join n k).toEmbedding
  let A : Set (Vertex (n+k)) := (T : Set _) \ face n k
  have good : Works r n k A := by
    refine ⟨Set.disjoint_left.mpr (fun _ h hf => h.2 hf), fills_iff_percolates.mp ?_⟩
    apply map_fills (join n k) (fun _ _ => join_edge.mp) _ hf
    intro u hu
    by_cases hz : join n k u ∈ face n k
    · exact Or.inl hz
    · refine Or.inr ⟨Finset.mem_map.mpr ⟨u,?_,rfl⟩,hz⟩
      exact hu.resolve_left (fun h => hz ((join_face u).2 h))
  exact (H_le good).trans ((Set.ncard_le_ncard (show A ⊆ (T : Set _) from fun _ h => h.1)).trans
    (by rw [Set.ncard_coe_finset]; exact (Finset.card_map _).le))

theorem product_optimal (r n k : ℕ) : ∃ S, ProductWorks r n k S ∧ S.card = H r n k := by
  classical
  obtain ⟨A,h,ha⟩ := H_attained r n k
  let e := (join n k).symm
  let S := A.toFinset.map e.toEmbedding
  refine ⟨S,?_,by simpa only [S,Finset.card_map,← Set.ncard_eq_toFinset_card'] using ha⟩
  apply map_fills e _ _ (fills_iff_percolates.mpr h.2)
  · intro v w hv
    apply join_edge.mpr
    simpa [e] using hv
  · intro v hv
    rcases hv with hf|hp
    · apply Or.inl; apply (join_face _).1; simpa [e] using hf
    · exact Or.inr (Finset.mem_map.mpr ⟨v, Set.mem_toFinset.mpr hp,rfl⟩)
end Hypercube.PrescribedFace
