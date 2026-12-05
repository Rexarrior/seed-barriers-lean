import GTAll.QueueColumnRankTail
import GTAll.SeedMixtureBound

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Clocks GTAll.Path GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
local instance rankMixtureSpace : MeasurableSpace (Finset V) := ⊤
local instance rankMixtureDiscrete : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

/-- One rank overflow charge before restricting to passage. Each fixed
partition uses its own exact uniform k-subset, then an iid completed column
array. The budget can be selected after observing the partition. -/
theorem exact_seed_rank_cap (k : ℕ) (hk : k≤Fintype.card V) (A : C → Finset V)
    (disj : ∀ c d,c≠d → Disjoint (A c) (A d)) (H : ℕ) {p t R : ℝ}
    (hp : 0<p) (h1 : p<1) (tp : 0<t) :
    let z (c : C) := (A c).card
    let γ : ℝ := k/(Fintype.card V:ℝ)
    let s₂ := ∑ c,(z c:ℝ)^2
    let s₃ := ∑ c,(z c:ℝ)^3
    let μ := seeds k hk
    let P := Measure.pi (fun c => cube (fun _ : Fin H × Fin (z c) => p) (fun _ => ⟨hp,h1⟩))
    let seeded (S : Finset V) := univ.filter (fun c => S∈seedHit (A c))
    H+(γ+p*H)*s₂+2*t≤R →
    (μ.prod P).real {x | R<(H:ℝ)+(ordinaryMass z (seeded x.1) H x.2 H:ℝ)}≤
      (γ+16*p*H)*s₃/t^2 := by
  let z (c : C) := (A c).card
  let γ : ℝ := k/(Fintype.card V:ℝ)
  let s₂ := ∑ c,(z c:ℝ)^2
  let s₃ := ∑ c,(z c:ℝ)^3
  let μ := seeds k hk
  let P := Measure.pi (fun c => cube (fun _ : Fin H × Fin (z c) => p) (fun _ => ⟨hp,h1⟩))
  let seeded (S : Finset V) := univ.filter (fun c => S∈seedHit (A c))
  let F (S : Finset V) (x : ∀ c,Bits (Fin H × Fin (z c))) := (ordinaryMass z (seeded S) H x H:ℝ)
  let F₀ (S : Finset V) := ∑ c,seedContribution (A c) S
  let E (S : Finset V) := ∫ x,F S x ∂P
  let G := {S | γ*s₂+t≤F₀ S}
  let D (S : Finset V) := {x | t≤F S x-E S}
  have mass (S x) : F S x=∑ c,if c∈seeded S ∨ columnTime H (z c) (x c)≤H then (z c:ℝ) else 0 := by
    simp only [F,ordinaryMass,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  have em (S : Finset V) : E S=componentMean A p S H := by
    have mu := exact_column_mean H H le_rfl z (seeded S) hp h1
    simpa only [E,mass,componentMean,seeded,mem_filter,mem_univ,true_and,z] using mu
  have discrete (S : Finset V) : P.real (D S)≤16*p*H*s₃/t^2 := by
    simpa only [D,E,mass,s₃] using column_mass_overflow H z (seeded S) hp h1 tp
  have seed : μ.real G≤γ*s₃/t^2 := seed_mass_overflow k hk A disj tp
  dsimp only
  intro margin
  have incl : {x : Finset V × (∀ c,Bits (Fin H × Fin (z c))) | R<(H:ℝ)+F x.1 x.2}⊆
      (G ×ˢ Set.univ)∪{x | x.2∈D x.1} := by
    rintro ⟨S,x⟩ event
    by_cases good : S∈G
    · exact Or.inl ⟨good,Set.mem_univ _⟩
    · right
      change t≤F S x-E S
      change ¬γ*s₂+t≤F₀ S at good
      have ub := queue_component_mean_upper A S H hp.le h1.le
      rw [←em] at ub
      change E S≤F₀ S+p*H*s₂ at ub
      change R<(H:ℝ)+F S x at event
      change (H:ℝ)+(γ+p*H)*s₂+2*t≤R at margin
      linarith only [lt_of_not_ge good,ub,event,margin]
  have seedsOnly : (μ.prod P).real (G ×ˢ Set.univ)=μ.real G := by simp [measureReal_prod_prod]
  apply (measureReal_mono (μ:=μ.prod P) incl).trans ((measureReal_union_le _ _).trans ?_)
  rw [seedsOnly]
  exact (add_le_add seed (finite_mixture_bound μ P D discrete)).trans_eq (by ring)

end GTAll.Quenched
