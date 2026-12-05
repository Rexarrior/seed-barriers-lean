import GTAll.QuenchedPhysicalPhaseTree
import GTAll.QuenchedGraphReadProbability
import GTAll.QuenchedFiniteTreeVariance
namespace GTAll.Service
open Finset Set MeasureTheory GTAll.Energy GTAll.Clocks GTAll.Quenched GTAll.Revealment
open Classical
local instance (priority := 2000) varianceVertexFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
local instance seedVarianceSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance seedVarianceDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
attribute [local irreducible] varianceC dirichlet originalPhaseTree originalCappedTree originalField crossesCaps unitPhase
set_option maxHeartbeats 1500000

/-- The conditional physical phase variance at any fixed environment and
numerical durations, with the actual two-cap failure event and the
Dirichlet form of the exact seed-averaged full phase. -/
theorem original_graph_phase_variance {n : ℕ} (r : Fin n → ℕ) (pos : ∀ v,0<r v)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent]
    (delay : Fin n → ℝ) (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (cap K : ℕ) (τ : ℝ) (a : ℕ) (ha : a≤Fintype.card (Fin n)) (pass : Finset (Fin n) → Bool)
    {p D : ℝ} (hp : 0<p) (h1 : p<1) (Dn : 0≤D)
    (size : (∃ S,pass S=true) → ∀ c,((ordinaryBlock r H c).card:ℝ)≤D) (t w α : ℝ) (m : ℕ) (mp : 0<m) :
    let M S := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) cap K (some τ)
    let order S := graphInitial r H S (labelOrder ord)
    let I := randomEdges (univ.filter (fun v => 2≤r v))
    let σ := seeds a ha
    let Q := cube (fun _ : ↥I => p) (fun _ => ⟨hp,h1⟩)
    let P := σ.prod Q
    let bad := {z : Finset (Fin n)×Bits ↥I | pass z.1=true ∧ crossesCaps (M z.1) (order z.1) (liftFree I z.2) τ}
    let φ (b : Bits ↥I) (S : Finset (Fin n)) := if pass S then
      unitPhase t w (originalField (M S) (order S) (liftFree I b) τ p α) else 1
    let Z b := ∫ S,φ b S ∂σ
    let γ := (a:ℝ)/n
    varianceC (fun _ => p) Z≤m*(m+1:ℝ)*(2*(γ+(cap.choose 2:ℝ)*p^2)+D*(γ+K*p))+
      8*P.real bad+dirichlet (fun _ => p) Z/(m+1) := by
  intro M order I σ Q P bad φ Z γ
  have geometry (S) : Geometry (M S) := by
    constructor
    · intro v hv
      have ht : 2≤r v := (mem_filter.mp hv).2
      simp [M,graphModel,ordinaryComponent,show r v≠1 by omega]
    · intro c root v; simp [M,graphModel,graphWalk,labelOrder_covers]
    · intro c root; exact (labelOrder_unique (walk c root)).filter _
  have valid (S) : ∀ t∈order S,(M S).component t.2=some t.1 := by
    rintro ⟨c,v⟩ hv
    exact ((graph_initial_mem r H S _ v c).mp hv).2.1
  let T (S : Finset (Fin n)) : Tree ↥I ℂ := originalPhaseTree (M S) (order S) (pass S) t w p α
  have compare (S : Finset (Fin n)) (b : Bits ↥I) := original_phase_tree_error (M S) (geometry S)
    (order S) (graph_initial_nodup r H S _ (labelOrder_unique ord)) (valid S) b τ rfl (pass S) t w p α
  have actual := original_graph_edge_query_bound r pos H delay ord scan walk cap K τ a ha pass hp h1 Dn size
  let δ := 2*(γ+(cap.choose 2:ℝ)*p^2)+D*(γ+K*p)
  have δn : 0≤δ := by dsimp only [δ,γ]; positivity
  have unit (S : Finset (Fin n)) (b : Bits ↥I) : ‖((T S).run b).2‖≤1 := by
    dsimp only [T]
    exact (compare S b).2.1.le
  have err (S : Finset (Fin n)) (b : Bits ↥I) : ‖φ b S-((T S).run b).2‖^2≤bad.indicator (fun _ => (4:ℝ)) (S,b) := by
    have h := (compare S b).2.2
    simpa only [Set.indicator_apply,bad,Set.mem_setOf_eq,φ,T] using h
  have read (i : ↥I) : P.real {z : Finset (Fin n)×Bits ↥I | i∈((T z.1).run z.2).1}≤δ := by
    have eq : {z : Finset (Fin n)×Bits ↥I | i∈((T z.1).run z.2).1}=
        {z | i∈((originalCappedTree (M z.1) (order z.1) (pass z.1)).run z.2).1} := by
      ext z
      simp only [Set.mem_setOf_eq,T,(compare z.1 z.2).1]
    rw [eq]
    exact (actual i).2
  exact finite_seed_tree_variance (fun _ : ↥I => p) (fun _ => ⟨hp,h1⟩) σ T φ unit bad err δn read m mp
end GTAll.Service
