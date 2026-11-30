import GTAll.QuenchedServiceClosureInvariant
import GTAll.OriginalEnergyContraction
namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Marks GTAll.ERCenter GTAll.Revealment
open scoped Classical
variable {n : ℕ}
local instance (priority := 2000) closureServiceEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

theorem labelled_service_geometry (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (delay : Fin n → ℝ) (scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (cap K : ℕ) (t : Option ℝ) :
    Geometry (graphModel r H S delay (labelOrder scan) (graphWalk r H walk) cap K t) := by
  constructor
  · intro v hv
    have h : 2≤r v := (mem_filter.mp hv).2
    simp [graphModel,ordinaryComponent,show r v≠1 by omega]
  · intro c root v; simp [graphModel,graphWalk,labelOrder_covers]
  · intro c root; exact (labelOrder_unique (walk c root)).filter _

theorem original_ordinary_component_data (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    (v : Fin n) (c : H.ConnectedComponent) (member : ordinaryComponent r H v=some c) :
    ∃ h : r v=1,H.connectedComponentMk ⟨v,h⟩=c := by
  by_cases one : r v=1
  · exact ⟨one,by simpa only [ordinaryComponent,dif_pos one,Option.some.injEq] using member⟩
  · simp [ordinaryComponent,one] at member

/-- Every service in the literal original-graph exploration is eventually
active in bootstrap from the very same seed set. The statement holds at all
caps, deadlines and service ranks, including an overshooting final bundle. -/
theorem original_recorded_services_in_closure {N : ℕ} (r : Fin n → ℕ) (positive : ∀ v,0<r v)
    (x : Address N (Fin n) → Bool) (S : Finset (Fin n)) (delay : Fin n → ℝ)
    (ord scan : Equiv.Perm (Fin n)) (walk : ((graph x).induce {v | r v=1}).ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (cap K f : ℕ) (t : Option ℝ) :
    let H := (graph x).induce {v | r v=1}
    let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) cap K t
    let order := graphInitial r H S (labelOrder ord)
    let s := initial order (∅ : Finset H.ConnectedComponent)
    let b (e : Sym2 (Fin n)) := x (.inl e)
    ∀ e∈((bundles M ∅ ∅ b f s).foldl (appendBundle M) s).history,e.vertex∈closure (graph x) r S := by
  intro H M order s b
  let A := closure (graph x) r S
  have seed : S⊆A := (closure_least (graph x) r S).1
  have geo : Geometry M := labelled_service_geometry r H S delay scan walk cap K t
  have valid := initial_valid M order ∅ (graph_initial_nodup r H S _ (labelOrder_unique ord))
    (fun a h => ((graph_initial_mem r H S _ _ _).mp h).2.1)
  have component (u v : Fin n) (c : H.ConnectedComponent)
      (um : ordinaryComponent r H u=some c) (vm : ordinaryComponent r H v=some c)
      (hit : u∈A ∨ ∃ w∈A,(graph x).Adj w u) : v∈A := by
    obtain ⟨ou,cu⟩ := original_ordinary_component_data r H u c um
    obtain ⟨ov,cv⟩ := original_ordinary_component_data r H v c vm
    exact ordinary_component_enters_closure (graph x) r positive S ⟨u,ou⟩ ⟨v,ov⟩ (cu.trans cv.symm) hit
  apply service_labels_in_closed_set M geo (graph x) b A (closure_fixed (graph x) r S) seed
    (fun _ _ _ ne edge => ⟨ne,edge⟩) (fun u hu w v c hw hv edge => component w v c hw hv (Or.inr ⟨u,hu,edge⟩)) ∅ ∅ f s valid
  intro e he
  obtain ⟨⟨c,v⟩,past,rfl⟩ := List.mem_map.mp he
  have data := (graph_initial_mem r H S (labelOrder ord) v c).mp (List.mem_filter.mp past).1
  obtain ⟨u,hs,hu⟩ := data.2.2
  exact component u v c hu data.2.1 (Or.inl (seed hs))
end GTAll.Service
