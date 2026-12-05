import GTAll.QuenchedCachedServiceWitness
import GTAll.QuenchedDeletedTargetPrice
namespace GTAll.Service
open Finset MeasureTheory GTAll.Energy GTAll.Revealment
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

def endpointEvidence (M : Model V C) (order : List (C×V)) (v : V) (b : Bits ↥(randomEdges M.slow)) : Prop :=
  (∃ c,(c,v)∈order) ∨
  (v∈M.slow ∧ v∈sources M order (∅,∅) (liftFree (randomEdges M.slow) b)) ∨
  ∃ c,M.component v=some c ∧ enters (simulation M order (∅,∅) (liftFree (randomEdges M.slow) b)) c

/-- Both deletion arguments refer to the same cached algorithm on the
same original undirected edge cube, at any fixed numerical durations. -/
theorem endpoint_evidence_price (M : Model V C) (g : Geometry M) (order : List (C×V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ t∈order,M.component t.2=some t.1)
    (v : V) {p : ℝ} (hp : 0<p) (h1 : p<1) :
    let Q := cube (fun _ : ↥(randomEdges M.slow) => p) (fun _ => ⟨hp,h1⟩)
    (v∈M.slow → v∉M.seed → 2≤M.threshold v →
      Q.real {b | endpointEvidence M order v b}≤(M.massCap.choose 2:ℝ)*p^2) ∧
    (∀ c,M.component v=some c → (c,v)∉order →
      Q.real {b | endpointEvidence M order v b}≤M.serviceCap*p*(members M c).card) := by
  intro Q
  constructor
  · intro slow privateSeed th
    apply (measureReal_mono (μ:=Q) (s₂:={b | v∈sources M order (∅,∅) (liftFree (randomEdges M.slow) b)}) ?_).trans
      (nonseed_outside_service_probability M g order uniq fixed (∅,∅) v slow privateSeed th hp h1)
    intro b hv
    rcases hv with ⟨c,init⟩|out|⟨c,comp,_⟩
    · have e := fixed (c,v) init
      rw [g.slow v slow] at e
      contradiction
    · exact out.2
    · rw [g.slow v slow] at comp
      contradiction
  · intro c comp absent
    apply (measureReal_mono (μ:=Q) (s₂:={b | enters (simulation M order (∅,∅) (liftFree (randomEdges M.slow) b)) c}) ?_).trans
      (component_entry_probability M g order uniq fixed (∅,∅) c hp h1)
    intro b hv
    rcases hv with ⟨a,init⟩|out|⟨a,id,enter⟩
    · have same : a=c := Option.some.inj ((fixed (a,v) init).symm.trans comp)
      exact (absent (same ▸ init)).elim
    · have e := g.slow v out.1
      rw [comp] at e
      contradiction
    · exact (Option.some.inj (id.symm.trans comp)) ▸ enter

theorem cached_edge_endpoint_disjunction (M : Model V C) (g : Geometry M) (order : List (C×V))
    (pass : Bool) (u v : V) (free : s(u,v)∈randomEdges M.slow) (b : Bits ↥(randomEdges M.slow))
    (hit : (⟨s(u,v),free⟩ : ↥(randomEdges M.slow))∈((originalCappedTree M order pass).run b).1) :
    pass=true ∧ (endpointEvidence M order u b ∨ endpointEvidence M order v b) := by
  obtain ⟨ok,z,atEdge,wit⟩ := queried_endpoint_witness M g order pass b hit
  refine ⟨ok,?_⟩
  rcases Sym2.mem_iff.mp atEdge with rfl|rfl
  · exact Or.inl wit
  · exact Or.inr wit
end GTAll.Service
