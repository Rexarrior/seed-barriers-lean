import GTAll.MarkGraph
import GTAll.MarkLaw

namespace GTAll.Marks
open Finset MeasureTheory
variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- Restrict iid bits along any injective deterministic relabelling. -/
theorem independent_subset {I J : Type*} [Fintype I] [Fintype J]
    (μ : Measure Bool) [IsProbabilityMeasure μ] (e : I ↪ J) :
    (Measure.pi (fun _ : J => μ)).map (fun f i => f (e i)) = Measure.pi (fun _ : I => μ) := by
  let a (_ : I → Bool) (i : I) := e i
  have h := replay_product μ (fun _ => 0) a (fun _ _ _ _ => rfl)
    (fun _ => e.injective) 1 (fun _ => Nat.zero_lt_one)
  simpa [a,replay] using h

/-- First t marks in a row have the binomial count distribution with t trials. -/
theorem row_count_law (μ : Measure Bool) [IsProbabilityMeasure μ] (t : ℕ) (ht : t ≤ n) :
    (Measure.pi (fun _ : Fin n => μ)).map (rowCount t) = binomLaw (Fin t) μ := by
  let e : Fin t ↪ Fin n := ⟨Fin.castLE ht,fun _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
  have hs := independent_subset μ e
  unfold binomLaw
  rw [← hs,Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  apply congrArg (fun f => (Measure.pi (fun _ : Fin n => μ)).map f)
  funext b
  change (univ.filter (fun j : Fin n => j.val < t ∧ b j = true)).card =
      (univ.filter (fun i : Fin t => b (e i) = true)).card
  symm
  apply card_bij (fun i _ => e i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,i.isLt,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => e.injective h
  · intro j hj
    obtain ⟨hj', hbit⟩ := (mem_filter.mp hj).2
    exact ⟨⟨j.val,hj'⟩,mem_filter.mpr ⟨mem_univ _,hbit⟩,Fin.ext rfl⟩

def nonseedCount (S : Finset V) (R : V → ℕ) (x : Cell n V → Bool) (t : ℕ) :=
  (univ.filter (fun i : {v // v ∉ S} => R i.val ≤ count x t i.val)).card

theorem active_card (S : Finset V) (R : V → ℕ) (x : Cell n V → Bool) (t : ℕ) :
    (active S R x t).card = S.card + nonseedCount S R x t := by
  let B := univ.filter (fun v : V => R v ≤ count x t v)
  have decomp : active S R x t = S ∪ (B \ S) := by
    ext v
    simp only [active,B,mem_union,mem_sdiff,mem_filter,mem_univ,true_and]
    tauto
  rw [decomp,card_union_of_disjoint (Finset.disjoint_left.mpr (fun _ h q => (mem_sdiff.mp q).2 h))]
  congr 1
  symm
  apply card_bij (fun v _ => v.val)
  · intro v hv
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩,v.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro v hv
    obtain ⟨hb,hs⟩ := mem_sdiff.mp hv
    exact ⟨⟨v,hs⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩,rfl⟩

/-- Exact first zero and positivity at all smaller ranks for the coupled
    original graph. Queue arithmetic is signed past stopping. -/
theorem extinction_queue (hn : Fintype.card V ≤ n) (S : Finset V) (R : V → ℕ)
    (ω : Address n V → Bool) :
    let x := latent S R ω
    let T := (closure (graph ω) R S).card
    let L (t : ℕ) : ℤ := S.card + (nonseedCount S R x t : ℤ) - t
    T ≤ n ∧ L T = 0 ∧ ∀ t < T, 0 < L t := by
  obtain ⟨bound,eq,early⟩ := graph_extinction hn S R ω
  dsimp only at eq early ⊢
  simp_rw [active_card] at eq early
  refine ⟨bound,by omega,?_⟩
  intro t ht
  have h := early t ht
  omega

/-- For every fixed seed set S, uniform or otherwise, the law uses exactly
    |V|−|S| independent trials. Identifying Q is hit_parameter and row_count_law. -/
theorem count_law (S : Finset V) (t : ℕ) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    Fintype.card {v // v ∉ S} = Fintype.card V-S.card ∧
    (experiment n V ν μ).map (fun s => nonseedCount S s.1 (latent S s.1 s.2) t) =
      binomLaw {v // v ∉ S} (hitLaw t n ν μ) := by
  refine ⟨by simp [Fintype.card_subtype_compl],?_⟩
  simpa [nonseedCount,crossed,rows,count,rowCount] using nonseed_law (n:=n) S t ν μ

end GTAll.Marks
