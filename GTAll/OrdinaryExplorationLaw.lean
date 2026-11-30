import GTAll.OrdinaryComponentExploration
import Mathlib.MeasureTheory.Measure.Real

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The restriction of the actual graph exploration to its first k
    padded rows has the full iid product law. The rank is deterministic
    and no conditioning on survival occurs in this identity. -/
theorem ordinary_prefix_law (n k : ℕ) (bound : k≤n) (u : V) (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let read (b : Address n V → Bool) (a : Fin k × V) := latent {u} (fun _ => 1) b (a.1.castLE bound,a.2)
    (Measure.pi (fun _ : Address n V => μ)).map read=Measure.pi (fun _ : Fin k × V => μ) := by
  let emb : Fin k × V ↪ Cell n V := ⟨fun a => (a.1.castLE bound,a.2),fun a b eq =>
    Prod.ext (Fin.ext (congrArg (fun i : Cell n V => i.1.val) eq)) (congrArg (fun i : Cell n V => i.2) eq)⟩
  have full := latent_product (n:=n) ({u} : Finset V) (fun _ => 1) μ
  have restrict := independent_subset μ emb
  rw [←full,Measure.map_map (measurable_of_countable _) (measurable_of_countable _)] at restrict
  exact restrict

/-- Explicit comparison of a physical connected-component tail with
    a binomial upper tail on km independent Bernoulli coordinates. -/
theorem ordinary_component_binomial_tail (n k : ℕ) (room : Fintype.card V≤n) (bound : k≤n) (u : V)
    (μ : Measure Bool) [IsProbabilityMeasure μ] :
    (Measure.pi (fun _ : Address n V => μ)).real {b | k<(univ.filter (fun v => (graph b).Reachable u v)).card}≤
      (Measure.pi (fun _ : Fin k × V => μ)).real {x | k≤(univ.filter (fun a => x a=true)).card} := by
  let read (b : Address n V → Bool) (a : Fin k × V) := latent {u} (fun _ => 1) b (a.1.castLE bound,a.2)
  let E := {x : Fin k × V → Bool | k≤(univ.filter (fun a => x a=true)).card}
  have equal (b : Address n V → Bool) : (univ.filter (fun a => read b a=true)).card =
      ∑ v : V,count (latent {u} (fun _ => 1) b) k v := by
    let A := univ.filter (fun a => read b a=true)
    have partition := card_eq_sum_card_fiberwise (s:=A) (t:=(univ : Finset V))
      (f:=fun i : Fin k × V => i.2) (fun _ _ => mem_univ _)
    refine partition.trans (sum_congr rfl ?_)
    intro v _
    apply card_bij (fun a _ => a.1.castLE bound)
    · rintro ⟨i,v'⟩ hi
      obtain ⟨inA,eq⟩ := mem_filter.mp hi
      change v'=v at eq; subst v'
      exact mem_filter.mpr ⟨mem_univ _,i.isLt,(mem_filter.mp inA).2⟩
    · rintro ⟨i,v'⟩ hi ⟨j,w'⟩ hj eq
      exact Prod.ext (Fin.ext (congrArg (fun l : Fin n => l.val) eq)) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    · intro i hi
      obtain ⟨lt,hit⟩ := (mem_filter.mp hi).2
      let j : Fin k := ⟨i.val,lt⟩
      have cast : j.castLE bound=i := Fin.ext rfl
      refine ⟨(j,v),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩,cast⟩
      change latent {u} (fun _ => 1) b (j.castLE bound,v)=true
      rwa [cast]
  have sub : {b : Address n V → Bool | k<(univ.filter (fun v => (graph b).Reachable u v)).card} ⊆ read ⁻¹' E := by
    intro b large
    change k≤(univ.filter (fun a => read b a=true)).card
    rw [equal]
    exact large_component_requires_marks u n k room b large
  have push := ordinary_prefix_law n k bound u μ
  change (Measure.pi (fun _ : Address n V => μ)).map read=_ at push
  exact (measureReal_mono sub).trans_eq ((map_measureReal_apply (measurable_of_countable read)
    (MeasurableSet.of_discrete (s:=E))).symm.trans (congrArg (fun ν : Measure _ => ν.real E) push))

end GTAll.Quenched
