import GTAll.RecursiveWitness
import GTAll.ForcedEdgeLaw

namespace GTAll.Service

open Finset GTAll.Revealment
variable {V : Type*} [Fintype V] [LinearOrder V]

omit [Fintype V] [LinearOrder V] in
/-- Allocate each missing upper service to its actual witness support. A
    vertex is paid once per distinct incident coordinate even if its recursive
    witness includes that coordinate several times. -/
theorem charge_distinct_supports (edges : Finset (Sym2 V)) (sources : Finset V)
    (b : Edges V) (absent : Sym2 V → V → Bool) (support : V → Finset (Sym2 V))
    (cost : V → ℕ) (covered : ∀ e∈edges,b e=true → ∀ v∈sources,absent e v=true → e∈support v)
    (paid : ∀ v∈sources,(support v).card≤cost v) :
    (∑ e ∈ edges,if b e then (sources.filter (fun v => absent e v)).card else 0) ≤
      ∑ v ∈ sources,cost v := by
  classical
  have expand (e) : (if b e then (sources.filter (fun v => absent e v)).card else 0) =
      ∑ v ∈ sources,if b e=true ∧ absent e v=true then 1 else 0 := by
    cases be : b e <;> simp only [be,Bool.false_eq_true,eq_self,false_and,true_and,ite_true,ite_false,Finset.sum_const_zero,Finset.card_filter]
  simp_rw [expand]
  rw [sum_comm]
  apply sum_le_sum
  intro v hv
  have cnt : (∑ e ∈ edges,if b e=true ∧ absent e v=true then 1 else 0) =
      (edges.filter (fun e => b e=true ∧ absent e v=true)).card := (Finset.card_filter _ _).symm
  rw [cnt]
  apply (card_le_card _).trans (paid v hv)
  intro e he
  obtain ⟨mem,on,out⟩ := mem_filter.mp he
  exact covered e mem on v hv out

/-- One physical witness family serves all original coordinates at once.
    Charging applies to any absence indicators covered by this same family.
    Timely realization in the full lower history is a separate assertion. -/
theorem physical_support_charge {C : Type*} [DecidableEq C] (M : Model V C) (g : Geometry M)
    (order : List (C × V)) (unique : (order.map Prod.snd).Nodup)
    (fixed : ∀ t∈order,M.component t.2=some t.1) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (f : ℕ) :
    let s := initial order blocked
    let qs := bundles M T blocked b f s
    let H := (qs.foldl (appendBundle M) s).history
    let U := labels (qs.map Bundle.source)
    ∃ W : V → Finset (Sym2 V),
      (∀ v∈U,Witness M order v (W v) ∧ (∀ i∈W v,b i=true) ∧ (W v).card≤scoreAt H v) ∧
      ∀ (edges : Finset (Sym2 V)) (absent : Sym2 V → V → Bool),
      (∀ e∈edges,b e=true → ∀ v∈U,absent e v=true → e∈W v) →
      (∑ e ∈ edges,if b e then (U.filter (fun v => absent e v)).card else 0) ≤ slowTotal M H := by
  classical
  let s := initial order blocked
  let qs := bundles M T blocked b f s
  let H := (qs.foldl (appendBundle M) s).history
  let U := labels (qs.map Bundle.source)
  have witness (v) (hv : v∈U) : ∃ W,Witness M order v W ∧
      (∀ i∈W,b i=true) ∧ W.card≤scoreAt H v := by
    obtain ⟨q,mem,eq⟩ : ∃ q∈qs,q.source.vertex=v := by simpa [U,labels] using hv
    subst v
    have source := preceding_source M s mem
    obtain ⟨W,tree,on,paid⟩ := physical_witnesses M g order unique fixed T blocked b f q.source source
    exact ⟨W,tree,on,paid.trans (scoreAt_mem source)⟩
  let W (v) := if hv : v∈U then (witness v hv).choose else ∅
  have spec v (hv : v ∈ U) : Witness M order v (W v) ∧ (∀ i∈W v,b i=true) ∧ (W v).card≤scoreAt H v := by
    simpa [W,hv] using (witness v hv).choose_spec
  refine ⟨W,spec,?_⟩
  intro edges absent use
  apply (charge_distinct_supports edges U b absent W (scoreAt H) use (fun v hv => (spec v hv).2.2)).trans
  exact (exterior_sources_cost M T blocked b s f).2

end GTAll.Service
