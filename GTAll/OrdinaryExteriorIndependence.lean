import GTAll.ComponentVarianceSplit
import GTAll.OrdinaryComponentExploration
import GTAll.ClockMean

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Marks
open Classical

private theorem disjoint_coordinates {I : Type*} [Fintype I] [DecidableEq I] (A : Finset I)
    (μ : Measure Bool) [IsProbabilityMeasure μ] (f g : (I → Bool) → ℝ)
    (ins : ∀ x y,(∀ i∈A,x i=y i) → f x=f y)
    (out : ∀ x y,(∀ i∈Aᶜ,x i=y i) → g x=g y) :
    IndepFun f g (Measure.pi fun _ : I => μ) := by
  let P := Measure.pi fun _ : I => μ
  have iid : iIndepFun (fun i : I => Function.eval (β:=fun _ : I => Bool) i) P := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)).mpr
    change P.map id=Measure.pi (fun i : I => P.map (Function.eval i))
    rw [Measure.map_id]
    change Measure.pi (fun _ : I => μ)=Measure.pi _
    apply congrArg Measure.pi
    funext i; exact (GTAll.Clocks.coordinate_law (fun _ : I => μ) i).map_eq.symm
  let fill (S : Finset I) (z : S → Bool) (i : I) := if hi : i∈S then z ⟨i,hi⟩ else false
  have law := iid.indepFun_finset A Aᶜ disjoint_compl_right (fun i => measurable_pi_apply i)
  have conv := law.comp (measurable_of_countable (fun y : A → Bool => f (fill A y)))
    (measurable_of_countable (fun y : ↥(Aᶜ) → Bool => g (fill Aᶜ y)))
  have first (x : I → Bool) : f (fill A (fun i => x i) )=f x := ins _ _ (fun i hi => by simp [fill,hi])
  have second (x : I → Bool) : g (fill Aᶜ (fun i => x i))=g x := out _ _ (fun i hi => by simp [fill,hi])
  simpa only [Function.comp_def,Function.eval,first,second] using conv

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- The induced graph on ordinary labels, presented with an arbitrary
injection into the full set of original graph vertices. -/
def embeddedOrdinary {n : ℕ} (e : W ↪ V) (x : Address n V → Bool) : SimpleGraph W :=
  (graph x).comap e

def componentAtom (G : SimpleGraph W) (T : Finset W) : Prop :=
  (G.induce (T : Set W)).Connected ∧ ∀ v∈T,∀ w∉T,¬G.Adj v w

omit [Fintype W] [DecidableEq W] in
/-- On the original undirected Bernoulli bits, the indicator that
the specified set is a whole component is independent of every
statistic of the graph induced outside that set. The ordinary
embedding and the set are fixed before drawing any graph bits. -/
theorem component_exterior_independent (n : ℕ) (e : W ↪ V) (T : Finset W) (μ : Measure Bool)
    [IsProbabilityMeasure μ] (stat : SimpleGraph {w : W // w∉T} → ℝ) :
    IndepFun (fun x : Address n V → Bool => if componentAtom (embeddedOrdinary e x) T then (1:ℝ) else 0)
      (fun x => stat ((embeddedOrdinary e x).induce {w | w∉T})) (Measure.pi fun _ => μ) := by
  let A : Finset (Address n V) := univ.filter fun i => ∃ z : Sym2 V,i=Sum.inl z ∧ ∃ v∈T,e v∈z
  apply disjoint_coordinates A μ
  · intro x y same
    have edge (v w : W) (inside : v∈T) : (embeddedOrdinary e x).Adj v w ↔ (embeddedOrdinary e y).Adj v w := by
      have mem : Sum.inl s(e v,e w)∈A := mem_filter.mpr ⟨mem_univ _,_,rfl,v,inside,Sym2.mem_mk_left _ _⟩
      change (_ ∧ x _=true) ↔ (_ ∧ y _=true)
      rw [same _ mem]
    have inner : (embeddedOrdinary e x).induce (T : Set W)=(embeddedOrdinary e y).induce (T : Set W) := by
      ext a b
      exact edge a b a.property
    have cut : (∀ v∈T,∀ w∉T,¬(embeddedOrdinary e x).Adj v w) ↔
        ∀ v∈T,∀ w∉T,¬(embeddedOrdinary e y).Adj v w := by
      constructor <;> intro h v hv w hw
      · exact fun adj => h v hv w hw ((edge v w hv).mpr adj)
      · exact fun adj => h v hv w hw ((edge v w hv).mp adj)
    by_cases test : componentAtom (embeddedOrdinary e y) T
    · have yes : componentAtom (embeddedOrdinary e x) T := ⟨inner ▸ test.1,cut.mpr test.2⟩
      simp [yes,test]
    · have no : ¬componentAtom (embeddedOrdinary e x) T := fun h => test ⟨inner ▸ h.1,cut.mp h.2⟩
      simp [no,test]
  · intro x y same
    apply congrArg stat
    ext a b
    have no : Sum.inl s(e a.val,e b.val)∉A := by
      intro mem
      obtain ⟨z,eq,v,hv,h⟩ := (mem_filter.mp mem).2
      obtain rfl := Sum.inl.inj eq
      rcases Sym2.mem_iff.mp h with va|vb
      · exact a.property (e.injective va ▸ hv)
      · exact b.property (e.injective vb ▸ hv)
    change (_ ∧ x _=true) ↔ (_ ∧ y _=true)
    exact and_congr_right' (congrArg (·=true) (same _ (mem_compl.mpr no)) |>.to_iff)

end GTAll.Quenched
