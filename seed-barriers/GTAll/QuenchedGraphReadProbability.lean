import GTAll.QuenchedGraphEndpointPrice
namespace GTAll.Service
open Finset Set MeasureTheory GTAll.Clocks GTAll.Quenched GTAll.Revealment
open Classical
local instance (priority := 2000) queryVertexFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
local instance seedReadSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance seedReadDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
set_option maxHeartbeats 1500000

/-- The manuscript's maximum revealment bound on the actual original
cube, for any fixed H, numerical durations, and private seed mask. -/
theorem original_graph_edge_query_bound {n : ℕ} (r : Fin n → ℕ) (pos : ∀ v,0<r v)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent]
    (delay : Fin n → ℝ) (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (cap K : ℕ) (τ : ℝ) (a : ℕ) (ha : a≤Fintype.card (Fin n)) (pass : Finset (Fin n) → Bool)
    {p D : ℝ} (hp : 0<p) (h1 : p<1) (Dn : 0≤D)
    (size : (∃ S,pass S=true) → ∀ c,((ordinaryBlock r H c).card:ℝ)≤D) :
    let M S := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) cap K (some τ)
    let order S := graphInitial r H S (labelOrder ord)
    let I := randomEdges (univ.filter (fun v => 2≤r v))
    let P := (seeds a ha).prod (cube (fun _ : ↥I => p) (fun _ => ⟨hp,h1⟩))
    let γ := (a:ℝ)/n
    ∀ i : ↥I,let E := {z : Finset (Fin n)×Bits ↥I | i∈((originalCappedTree (M z.1) (order z.1) (pass z.1)).run z.2).1}
      ((¬∃ S,pass S=true) → P.real E=0) ∧ P.real E≤2*(γ+(cap.choose 2:ℝ)*p^2)+D*(γ+K*p) := by
  intro M order I P γ i E
  let A := γ+(cap.choose 2:ℝ)*p^2
  let V (v : Fin n) := {z : Finset (Fin n)×Bits ↥I | pass z.1=true ∧ endpointEvidence (M z.1) (order z.1) v z.2}
  have geom (S) : Geometry (M S) := by
    constructor
    · intro v hv
      have two : 2≤r v := (mem_filter.mp hv).2
      simp [M,graphModel,ordinaryComponent,show r v≠1 by omega]
    · intro c root v; simp [M,graphModel,graphWalk,labelOrder_covers]
    · intro c root; exact (labelOrder_unique (walk c root)).filter _
  have emptyCase (none : ¬∃ S,pass S=true) : P.real E=0 := by
    have zero : E=∅ := Set.eq_empty_iff_forall_not_mem.mpr (fun z read =>
      none ⟨z.1,(queried_endpoint_witness (M z.1) (geom z.1) (order z.1) (pass z.1) z.2 read).1⟩)
    rw [zero,measureReal_empty]
  refine ⟨emptyCase,?_⟩
  have γn : 0≤γ := by dsimp only [γ]; positivity
  have An : 0≤A := by dsimp only [A]; positivity
  have qn : 0≤γ+K*p := by positivity
  by_cases any : ∃ S,pass S=true
  · obtain ⟨slow,fast⟩ := original_graph_endpoint_prices r H delay ord scan walk cap K τ a ha pass hp h1
    have paid (v : Fin n) : P.real (V v)≤A+D*(γ+K*p) := by
      by_cases two : 2≤r v
      · exact (slow v two).trans (le_add_of_nonneg_right (mul_nonneg Dn qn))
      · have one : r v=1 := by have := pos v; omega
        let c := H.connectedComponentMk ⟨v,one⟩
        have own : ordinaryComponent r H v=some c := by simp [ordinaryComponent,one,c]
        exact ((fast v c own).trans (mul_le_mul_of_nonneg_right (size any c) qn)).trans (le_add_of_nonneg_left An)
    obtain ⟨e,free⟩ := i
    induction e using Sym2.inductionOn with
    | _ u v =>
      have cover : E⊆V u∪V v := by
        intro z read
        obtain ⟨mask,uServed|vServed⟩ := cached_edge_endpoint_disjunction (M z.1) (geom z.1) (order z.1)
          (pass z.1) u v free z.2 read
        · exact Or.inl ⟨mask,uServed⟩
        · exact Or.inr ⟨mask,vServed⟩
      have cost := (measureReal_mono (μ:=P) cover).trans (measureReal_union_le _ _)
      obtain ⟨s,hs,endpoint⟩ := (mem_filter.mp free).2.2
      have two : 2≤r s := (mem_filter.mp hs).2
      rcases Sym2.mem_iff.mp endpoint with rfl|rfl
      · exact cost.trans ((add_le_add (slow _ two) (paid _)).trans_eq (by dsimp only [A]; ring))
      · exact cost.trans ((add_le_add (paid _) (slow _ two)).trans_eq (by dsimp only [A]; ring))
  · rw [emptyCase any]
    positivity
end GTAll.Service
