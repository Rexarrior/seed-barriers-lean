import GTAll.ServiceGraph

namespace GTAll.Service

open Finset GTAll.Revealment
variable {n : ℕ}
abbrev Vertex (n : ℕ) := Fin n

local instance (priority := 2000) : DecidableEq (Vertex n) :=
  (inferInstance : LinearOrder (Vertex n)).toDecidableEq

def labelOrder (π : Equiv.Perm (Vertex n)) : List (Vertex n) := (List.finRange n).map π

theorem labelOrder_unique (π : Equiv.Perm (Vertex n)) : (labelOrder π).Nodup :=
  (List.nodup_finRange n).map π.injective

theorem labelOrder_covers (π : Equiv.Perm (Vertex n)) (v : Vertex n) : v ∈ labelOrder π :=
  List.mem_map.mpr ⟨π.symm v,List.mem_finRange _,π.apply_symm_apply _⟩

/-- Every component/root has a fixed traversal order. Filtering a label
    permutation to its component includes, in particular, any frozen legal
    breadth-first order on the original graph H. -/
noncomputable def graphWalk (r : Vertex n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (π : H.ConnectedComponent → Vertex n → Equiv.Perm (Vertex n))
    (c : H.ConnectedComponent) (root : Vertex n) :=
  (labelOrder (π c root)).filter (fun v => decide (ordinaryComponent r H v=some c))

/-- Fixed graph environment H, arbitrary numerical delays, deterministic
    tie/scan/traversal orders, an exact fixed seed subset, and original edge
    bits. Both capped-process inequalities and their solved form are obtained
    simultaneously. Positive finite delays and service cap are allowed as in
    the manuscript; the deterministic bound is stronger in these parameters. -/
theorem original_graph_contraction (r : Vertex n → ℕ) (positive : ∀ v,0<r v)
    (H : SimpleGraph {v // r v=1}) [DecidableRel H.Adj] [DecidableEq H.ConnectedComponent]
    (S : Finset (Vertex n)) (delay : Vertex n → ℝ) (timeZero scan : Equiv.Perm (Vertex n))
    (walk : H.ConnectedComponent → Vertex n → Equiv.Perm (Vertex n))
    (cap K : ℕ) (capPos : 0<cap) (deadline : Option ℝ) {p : ℝ} (hp : 0<p) (h1 : p<1) :
    let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) cap K deadline
    let order := graphInitial r H S (labelOrder timeZero)
    let AF := originalMax M p (F M order)
    let AL := originalMax M p (L M order)
    let U := u₀ M p
    let G := gain M p
    AF ≤ U*(K+AL) ∧ AL ≤ cap*G + G*(AF+AL) ∧
      (0<1-(1+U)*G →
        let bound := G*(cap+U*K)/(1-(1+U)*G)
        AL ≤ bound ∧ AF ≤ U*(K+bound)) := by
  let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) cap K deadline
  let initialOrder := graphInitial r H S (labelOrder timeZero)
  have geom : Geometry M := by
    constructor
    · intro v hv
      have bound : 2≤r v := (mem_filter.mp hv).2
      simp [M,graphModel,ordinaryComponent,show r v ≠ 1 by omega]
    · intro c root v
      simp [M,graphModel,graphWalk,labelOrder_covers]
    · intro c root
      exact (labelOrder_unique (walk c root)).filter _
  have uniq := graph_initial_nodup r H S (labelOrder timeZero) (labelOrder_unique _)
  have correct : ∀ t ∈ initialOrder,M.component t.2=some t.1 := by
    rintro ⟨c,v⟩ h
    exact ((graph_initial_mem r H S _ v c).mp h).2.1
  have partition (v : Vertex n) : M.component v=none ↔ v∈M.slow := by
    have pos := positive v
    by_cases one : r v=1 <;> simp [M,graphModel,ordinaryComponent,one]; omega
  have cf := original_max_eq M geom initialOrder hp h1 (fun H => (ordinaryTotal M H:ℝ))
  have cl := original_max_eq M geom initialOrder hp h1 (fun H => (slowTotal M H:ℝ))
  change originalMax M p (F M initialOrder)=maxExpected p (F M initialOrder) at cf
  change originalMax M p (L M initialOrder)=maxExpected p (L M initialOrder) at cl
  simpa only [←cf,←cl] using all_parent_contraction M geom partition (fun v hv => (mem_filter.mp hv).2)
    capPos initialOrder uniq correct hp h1

end GTAll.Service
