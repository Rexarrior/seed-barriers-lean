import GTAll.TimedHistory

namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- Full service-by-deadline is monotone in the original undirected graph,
    with the same numerical delays and seed set. Individual service times
    may advance even when the eventual activated set stays unchanged. -/
theorem full_edge_monotone (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (delay : ∀ u∈M.slow,0≤M.delay u) (positive : ∀ u∈M.slow,0<M.threshold u)
    (a b : Edges V) (incl : ∀ e,a e=true → b e=true) (t : ℝ) (nn : 0≤t) :
    labels (fullHistory M order a t) ⊆ labels (fullHistory M order b t) := by
  let N := Fintype.card V
  let A := through (withCaps M N (N+1)) t
  have ga : Geometry A := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  intro v hv
  obtain ⟨e,he,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  subst v
  obtain ⟨W,on,_,ready⟩ := every_timed_witness A ga order unique fixed complete delay positive
    ∅ ∅ a (N+1) e he
  have fast : ServedBy M order b e.time e.vertex := ready b (fun i hi => incl i (on i hi))
  exact servedBy_mono M order b (full_by_time M order a t nn e he) fast

/-- The exact physical cap-failure event is increasing in all variable
    edge bits for the shared delay vector. Both total mass and the number
    of nonordinary services are computed in the full history. -/
def crossesCaps (M : Model V C) (order : List (C × V)) (b : Edges V) (t : ℝ) : Prop :=
  let used := labels (fullHistory M order b t)
  M.massCap<used.card ∨ M.serviceCap≤(M.slow∩used).card

theorem cap_failure_monotone (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (delay : ∀ u∈M.slow,0≤M.delay u) (positive : ∀ u∈M.slow,0<M.threshold u)
    (a b : Edges V) (incl : ∀ e,a e=true → b e=true) (t : ℝ) (nn : 0≤t) :
    crossesCaps M order a t → crossesCaps M order b t := by
  have sub := full_edge_monotone M g order unique fixed complete delay positive a b incl t nn
  intro fail
  rcases fail with mass | count
  · exact Or.inl (mass.trans_le (card_le_card sub))
  · exact Or.inr (count.trans (card_le_card (inter_subset_inter_left sub)))

end GTAll.Service
