import GTAll.QuenchedEndpointPrice
import GTAll.QuenchedPrivateSeedPrice
import GTAll.QueueGraphProfile
namespace GTAll.Service
open Finset MeasureTheory GTAll.Clocks GTAll.Revealment GTAll.Quenched
open Classical
local instance (priority := 2000) queryPriceFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
local instance seedQueryPriceSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance seedQueryPriceDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
set_option maxHeartbeats 1000000

/-- Prices for either kind of endpoint on a fixed original labelled
environment and a fixed numerical vector of service durations. The seed
mask may be arbitrary and may depend on the entire seed set. -/
theorem original_graph_endpoint_prices {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (delay : Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (cap K : ℕ) (τ : ℝ)
    (a : ℕ) (ha : a≤Fintype.card (Fin n)) (pass : Finset (Fin n) → Bool) {p : ℝ} (hp : 0<p) (h1 : p<1) :
    let M S := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) cap K (some τ)
    let order S := graphInitial r H S (labelOrder ord)
    let I := randomEdges (univ.filter (fun v => 2≤r v))
    let Q := cube (fun _ : ↥I => p) (fun _ => ⟨hp,h1⟩)
    let P := (seeds a ha).prod Q
    let E (v : Fin n) := {z : Finset (Fin n)×Bits ↥I | pass z.1=true ∧ endpointEvidence (M z.1) (order z.1) v z.2}
    let γ := (a:ℝ)/n
    (∀ v,2≤r v → P.real (E v)≤γ+(cap.choose 2:ℝ)*p^2) ∧
    (∀ v c,ordinaryComponent r H v=some c → P.real (E v)≤(ordinaryBlock r H c).card*(γ+K*p)) := by
  intro M order I Q P E γ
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
  let F (v : Fin n) (S : Finset (Fin n)) := {b : Bits ↥I | pass S=true ∧ endpointEvidence (M S) (order S) v b}
  have sub (v S) : F v S⊆{b | endpointEvidence (M S) (order S) v b} := fun _ hz => hz.2
  have costs (v S) := endpoint_evidence_price (M S) (geometry S) (order S)
    (graph_initial_nodup r H S _ (labelOrder_unique ord)) (valid S) v hp h1
  constructor
  · intro v slow
    let event := {S : Finset (Fin n) | v∈S}
    have bound (S : Finset (Fin n)) (miss : S∉event) : Q.real (F v S)≤(cap.choose 2:ℝ)*p^2 :=
      (measureReal_mono (μ:=Q) (sub v S)).trans ((costs v S).1 (mem_filter.mpr ⟨mem_univ _,slow⟩) miss slow)
    have raw := private_seed_exception_price a ha Q event (F v) (by positivity) bound
    simpa only [event,uniform_seed_marginal,Fintype.card_fin] using raw
  · intro v c comp
    let block := ordinaryBlock r H c
    have bound (S : Finset (Fin n)) (miss : Disjoint S block) : Q.real (F v S)≤K*p*block.card := by
      have absent : (c,v)∉order S := by
        intro init
        obtain ⟨s,hs,belongs⟩ := ((graph_initial_mem r H S _ v c).mp init).2.2
        have member : s∈members (M S) c := mem_filter.mpr ⟨mem_univ _,belongs⟩
        rw [graph_members_ordinary_block] at member
        exact Finset.disjoint_left.mp miss hs member
      have price := (measureReal_mono (μ:=Q) (sub v S)).trans ((costs v S).2 c comp absent)
      change Q.real (F v S)≤(K:ℝ)*p*((members (M S) c).card:ℝ) at price
      rw [graph_members_ordinary_block] at price
      exact price
    have raw := private_seed_block_price a ha Q block (F v) (by positivity : 0≤(K:ℝ)*p*block.card) bound
    apply raw.trans_eq
    simp only [Fintype.card_fin,γ,block]; ring
end GTAll.Service
