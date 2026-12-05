import GTAll.TimedHistory
import GTAll.UnreadDiscrepancy

namespace GTAll.Service
open Finset GTAll.Energy GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

noncomputable def upperSources (M : Model V C) (order : List (C × V)) (b : Edges V) :=
  labels ((bundles M ∅ ∅ b M.serviceCap (initial order ∅)).map Bundle.source)

noncomputable def missingSources (M : Model V C) (order : List (C × V)) (t : ℝ)
    (e : Sym2 V) (b : Edges V) :=
  (upperSources M order b).filter (fun v => ¬ServedBy M order (Function.update b e false) t v)

theorem original_rank_charge (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (delay : ∀ u∈M.slow,0≤M.delay u) (positive : ∀ u∈M.slow,0<M.threshold u)
    (t : ℝ) (nonneg : 0≤t) (deadline : M.deadline=some t) (b : Edges V) (edges : Finset (Sym2 V)) :
    let s := initial order ∅
    let H := ((bundles M ∅ ∅ b M.serviceCap s).foldl (appendBundle M) s).history
    (∑ e ∈ edges,if b e then (missingSources M order t e b).card else 0) ≤ slowTotal M H := by
  let s := initial order (∅ : Finset C)
  let qs := bundles M ∅ ∅ b M.serviceCap s
  let H := (qs.foldl (appendBundle M) s).history
  let U := upperSources M order b
  have same : through M t=M := by cases M; simp_all [through]
  have bounded : ∀ e∈H,e.time≤t := by
    have endTime := full_history_by_deadline M ∅ ∅ b M.serviceCap s t (fun e he => by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
      exact nonneg)
    simpa only [same,H,qs] using endTime
  have cert (v) (hv : v∈U) : ∃ W : Finset (Sym2 V),
      (∀ i∈W,b i=true) ∧ W.card≤scoreAt H v ∧ (∀ y : Edges V,(∀ i∈W,y i=true) → ServedBy M order y t v) := by
    obtain ⟨q,hq,eq⟩ : ∃ q∈qs,q.source.vertex=v := by simpa [U,upperSources,qs,s,labels] using hv
    subst v
    have member := preceding_source M s hq
    obtain ⟨W,on,paid,realize⟩ := every_timed_witness M g order unique fixed complete delay positive ∅ ∅ b M.serviceCap q.source member
    exact ⟨W,on,paid.trans (scoreAt_mem member),fun y active => servedBy_mono M order y (bounded _ member) (realize y active)⟩
  let W (v : V) := if hv : v∈U then (cert v hv).choose else ∅
  have spec (v) (hv : v∈U) : (∀ i∈W v,b i=true) ∧ (W v).card≤scoreAt H v ∧
      (∀ y : Edges V,(∀ i∈W v,y i=true) → ServedBy M order y t v) := by
    simpa [W,hv] using (cert v hv).choose_spec
  let absent (e : Sym2 V) (v : V) := decide (¬ServedBy M order (Function.update b e false) t v)
  have use (e : Sym2 V) (_ : e∈edges) (_ : b e=true) (v : V) (hv : v∈U) (miss : absent e v=true) : e∈W v := by
    by_contra no
    exact (of_decide_eq_true miss) ((spec v hv).2.2 _ (erase_nonwitness b _ (spec v hv).1 e no))
  have charge := charge_distinct_supports edges U b absent W (scoreAt H) use (fun v hv => (spec v hv).2.1)
  have total : (∑ v∈U,scoreAt H v)≤slowTotal M H := (exterior_sources_cost M ∅ ∅ b s M.serviceCap).2
  simpa [missingSources,U,absent] using charge.trans total

/-- The original v-weighted sum of additional nonordinary services is
    paid by the original unconditional capped score at these fixed delays.
    The compared graph is forced on, the missing set uses the full forced-off
    physical history through the very same deadline. -/
theorem rank_moment (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (delay : ∀ u∈M.slow,0≤M.delay u) (positive : ∀ u∈M.slow,0<M.threshold u)
    (t : ℝ) (nonneg : 0≤t) (deadline : M.deadline=some t) {p : ℝ} (hp : 0<p) (h1 : p<1) :
    let s := initial order ∅
    let cost := fun b => (slowTotal M ((bundles M ∅ ∅ b M.serviceCap s).foldl (appendBundle M) s).history:ℝ)
    (∑ e ∈ randomEdges M.slow,p*(1-p)*GTAll.Revealment.expect (fun _ => p)
      (fun b => ((missingSources M order t e (Function.update b e true)).card:ℝ))) ≤
      (1-p)*GTAll.Revealment.expect (fun _ => p) cost := by
  apply integrate_witness_cost hp h1 (randomEdges M.slow) (fun e b => ((missingSources M order t e b).card:ℝ))
  intro b
  exact_mod_cast original_rank_charge M g order unique fixed complete delay positive t nonneg deadline b (randomEdges M.slow)

end GTAll.Service
