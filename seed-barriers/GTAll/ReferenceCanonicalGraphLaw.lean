import GTAll.ReferenceOriginalFactors
import GTAll.QueueGraphCutoffIdentity
import GTAll.QueueFullGraphWord

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.GaussianLimit GTAll.Revealment GTAll.Path
open Classical
set_option maxHeartbeats 1200000
variable {n : ℕ}
local instance (priority := 2000) originalReferenceFinEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- Exact finite conditional law of the normalized reference on the original
graph word, for every frozen seed identity, every ordering and every delay.
Only original free edges and independent completion cells are sampled.
The product on the right is the canonical column-hit law. -/
theorem original_graph_reference_law (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (delay : Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f h : ℕ) (room : h≤f)
    {p : ℝ} (hp : 0<p) (p1 : p<1) (α : ℝ) :
    let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let Z (u : H.ConnectedComponent) := (ordinaryBlock r H u).card
    let seen := univ.filter (fun u => S∈seedHit (ordinaryBlock r H u))
    let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
    let P := Measure.pi (fun _ : ↥(randomEdges M.slow) ⊕ I => coin p p1.le)
    let q (u : H.ConnectedComponent) := (1-p)^(h*Z u)
    let β (u : H.ConnectedComponent) := coin (1-q u) (sub_le_self _ (pow_nonneg (sub_nonneg.mpr p1.le) _))
    let a (u : H.ConnectedComponent) := if u∈seen then 0 else α*Z u
    P.map (fun x => α*((ordinaryMass (fun u => (members M u).card) seen f (wordColumns M (earlyGraphWord r H S delay ord scan walk f x)) h:ℝ)-
      expectedMass M seen p h))=(Measure.pi β).map (weightedBernoulli β a) := by
  intro M Z seen I P q β a
  let order := graphInitial r H S (labelOrder ord)
  have geo : Geometry M := by
    constructor
    · intro v hv
      have ht : 2≤r v := (mem_filter.mp hv).2
      simp [M,graphModel,ordinaryComponent,show r v≠1 by omega]
    · intro c root v; simp [M,graphModel,graphWalk,labelOrder_covers]
    · intro c root; exact (labelOrder_unique (walk c root)).filter _
  have valid : ∀ a∈order,M.component a.2=some a.1 := by
    rintro ⟨c,v⟩ hv
    exact ((graph_initial_mem r H S _ v c).mp hv).2.1
  have blocks : members M=ordinaryBlock r H := funext (graph_members_ordinary_block r H S delay _ _ _ _ _)
  have seenId : (initial order (∅ : Finset H.ConnectedComponent)).seen=seen := by
    change (initial (graphInitial r H S (labelOrder ord)) ∅).seen=_
    rw [initial_physical_components r H S delay ord scan walk]
    have old := funext (graph_members_ordinary_block r H ∅ delay (labelOrder scan) (graphWalk r H walk) n (n+1) none)
    rw [old]
  let b (u : H.ConnectedComponent) := (cube (fun _ : Fin f × Fin ((members M u).card) => p) (fun _ => ⟨hp,p1⟩)).map
    (fun x => decide (columnTime f ((members M u).card) x≤h))
  have law := physical_reference_factors M geo (fun _ hv => Nat.zero_lt_of_lt (mem_filter.mp hv).2)
    order (graph_initial_nodup r H S _ (labelOrder_unique _)) valid f h room hp p1 α
  have params (u : H.ConnectedComponent) : (b u).real {true}=1-q u := by
    simpa only [q,Z,←blocks,b] using law.1 u
  have eq : b=β := by
    funext u
    letI : IsProbabilityMeasure (b u) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
    letI : IsProbabilityMeasure (β u) := by dsimp [β]; infer_instance
    have lo : 0≤1-q u := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p1.le) (sub_le_self _ hp.le))
    have t : (b u).real {true}=(β u).real {true} := (params u).trans (coin_atom (1-q u) lo _ true).symm
    apply ext_iff_measureReal_singleton.mpr
    intro v
    cases v with
    | true => exact t
    | false =>
      rw [show ({false}:Set Bool)=({true}:Set Bool)ᶜ by ext v; cases v <;> simp]
      simp only [measureReal_compl MeasurableSet.of_discrete,measureReal_univ_eq_one,t]
  let z (u : H.ConnectedComponent) := (members M u).card
  let T := (initial order (∅ : Finset H.ConnectedComponent)).seen
  have id := law.2
  change P.map (fun x => α*((ordinaryMass z T f (wordColumns M (earlyGraphWord r H S delay ord scan walk f x)) h:ℝ)-
    expectedMass M T p h))=(Measure.pi b).map (weightedBernoulli b (fun u => if u∈T then 0 else α*z u)) at id
  have zId : z=Z := by dsimp only [z,Z]; rw [blocks]
  have weights : (fun u => if u∈T then 0 else α*z u)=a := by
    funext u
    dsimp only [a]
    rw [zId,show T=seen from seenId]
  rw [weights,eq,show T=seen from seenId] at id
  exact id

end GTAll.Service
