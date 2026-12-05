import GTAll.QueueExactRankCap
import GTAll.QueueSeededProductTransfer
import GTAll.DeadlineWordTails

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Clocks GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]
local instance queueFlatSeedOverflowSpace : MeasurableSpace (Finset V) := ⊤
local instance queueFlatSeedOverflowDiscrete : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

/-- A single terminal-rank overflow estimate on the joint law of an exact
seed set and the full flat physical word. The grouped rows are projected
inside the proof and retain their original labelled component sizes. -/
theorem flat_word_seed_overflow (M : Model V C) (k : ℕ) (hk : k≤Fintype.card V) (f : ℕ)
    {p t R : ℝ} (hp : 0<p) (p1 : p<1) (tp : 0<t) :
    let n := Fintype.card V
    let A := members M
    let z (c : C) := (A c).card
    let γ : ℝ := k/n
    let s₂ := ∑ c,(z c:ℝ)^2
    let s₃ := ∑ c,(z c:ℝ)^3
    let μ := seeds k hk
    let Q := Measure.pi (fun _ : PhysicalCell V f n => coin p p1.le)
    let seeded (S : Finset V) := univ.filter (fun c => S∈seedHit (A c))
    f+(γ+p*f)*s₂+2*t≤R →
    (μ.prod Q).real {x | R<(f:ℝ)+(ordinaryMass z (seeded x.1) f (wordColumns M x.2) f:ℝ)}≤
      (γ+16*p*f)*s₃/t^2 := by
  let n := Fintype.card V
  let A := members M
  let z (c : C) := (A c).card
  let μ := seeds k hk
  let Q := Measure.pi (fun _ : PhysicalCell V f n => coin p p1.le)
  let P := Measure.pi (fun c => cube (fun _ : Fin f × Fin (z c) => p) (fun _ => ⟨hp,p1⟩))
  let seeded (S : Finset V) := univ.filter (fun c => S∈seedHit (A c))
  let E := {x : Finset V × (∀ c,Bits (Fin f × Fin (z c))) | R<(f:ℝ)+(ordinaryMass z (seeded x.1) f x.2 f:ℝ)}
  let F (x : Finset V × (PhysicalCell V f n → Bool)) := (x.1,wordColumns M x.2)
  have law : Q.map (wordColumns M)=P := injective_grouped_bits _ (componentWordEmbedding M f n) (coin p p1.le)
  have joint : (μ.prod Q).map F=μ.prod P := original_seed_word_product μ Q P (fun _ => wordColumns M) (fun _ => law)
  have disj (c d : C) (cd : c≠d) : Disjoint (A c) (A d) := by
    apply disjoint_left.mpr
    intro v vc vd
    exact cd (Option.some.inj (((mem_filter.mp vc).2).symm.trans (mem_filter.mp vd).2))
  dsimp only
  intro margin
  change (μ.prod Q).real (F ⁻¹' E)≤_
  rw [←map_measureReal_apply (measurable_of_countable F) MeasurableSet.of_discrete,joint]
  exact exact_seed_rank_cap k hk A disj f hp p1 tp margin

end GTAll.Service
