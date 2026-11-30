import GTAll.DeadlineActualBernstein
import GTAll.DeadlineExponentForRows
import GTAll.DeadlineGraphComplement

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Revealment GTAll.Clocks Real
open Classical
local instance (priority := 2000) physicalScaleEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

attribute [local irreducible] fullState withDelay liftFree expectedMass members

/-- On the original graph and clock law, the exponential constants in the
physical success bound are uniform over every environment that meets the
explicit deterministic budgets. The coefficient and observer hypotheses here
are intermediate obligations for the manuscript mask. -/
theorem original_deadline_uniform_cost {B tC bC V₁ V₂ D₀ α β γ : ℝ}
    (Bp : 0<B) (tP : 0<tC) (bP : 0<bC) (vp₁ : 0<V₁) (vp₂ : 0<V₂) (maxP : 0<D₀)
    (αp : 0<α) (βp : 0<β) (γp : 0<γ) :
    ∃ c₇>0,∃ c₈>0,∀ {n k : ℕ} (r : Fin n → ℕ) (_pos : ∀ v,0<r v)
      (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k)
      (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
      (l u K cap R : ℕ), l≤u → 0<u → u<K → u≤n → R≤n →
      ∀ {d D τ k₀ a e₀ s m U e : ℝ} (ρ : ℕ → ℝ) (edge : d/n<1),
      0<(n:ℝ) → 1≤d → 1≤log n → 0<D → 0<m → 0<U → 0<e → 2*a≤m → 0≤a →
      let ℓ := log n
      let p := d/n
      let t := tC*n/(d^3*ℓ^5)
      let b := bC*n/(d^4*ℓ^5)
      let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
      let order := graphInitial r H S.val (labelOrder ord)
      let z (c : H.ConnectedComponent) := (members M c).card
      let seeded := (initial order (∅ : Finset H.ConnectedComponent)).seen
      let L₂ := M.slow.filter (fun v => r v=2)
      let L₃ := M.slow.filter (fun v => r v≠2)
      let N := ((L₂ \ S.val).card:ℝ)
      let T := (L₂.card:ℝ)
      let ψ (h : ℕ) := k₀+T*p^2*(ρ h)^2/2-h
      let I := randomEdges M.slow
      let P := (Measure.pi (fun _ : ↥I => coin p edge.le)).prod (clockProduct n)
      let st (z : Bits ↥I × (Fin n → ℝ)) := fullState (withDelay M z.2) order (liftFree I z.1) τ
      (∀ i<u,m≤ψ i) → prefixSum u l (fun i => ((ψ i)⁻¹)^2)≤U → prefixSum u u (fun i => ((ψ i)⁻¹)^2)≤U →
      prefixSum u l (fun i => (ψ i)⁻¹)+(e+2*a*U)≤τ → τ≤prefixSum u u (fun i => (ψ i)⁻¹)-(e+2*a*U) →
      (∀ c,(z c:ℝ)≤D) → (∀ h≤u,|(h:ℝ)+expectedMass M seeded p h-ρ h|≤e₀) →
      |((M.slow∩S.val).card:ℝ)-k₀|≤s → (∀ h≤u,0≤ρ h ∧ ρ h+(t+e₀)≤R) → ρ u+(t+e₀)≤cap →
      s+2*b+N*((p*R)^3/3+p^2*R/2)+(T-N)*p^2*(R:ℝ)^2/2+T*p^2*R*(t+e₀)≤a →
      ((L₃ \ S.val).card:ℝ)*(R.choose 3:ℝ)*p^3≤b/2 →
      p*u*(∑ c,(z c:ℝ)^3)≤V₁*n/d → N*(R.choose 2:ℝ)*p^2≤V₂*n/d^4 →
      D≤D₀*d^2*ℓ → α*ℓ^2≤e → U≤β*ℓ^6/(B*n/d^4) → γ*(B*n/d^4)/ℓ^4≤m →
      1-(6*((n:ℝ)+1)*exp (-c₇*n/(d^5*ℓ^10))+6*exp (-c₈*n/(d^4*ℓ^2)))≤
        P.real {z | l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (st z).history.length≤cap} := by
  obtain ⟨c₇,c7,c₈,c8,pay⟩ := deadline_all_exponents Bp tP bP vp₁ vp₂ maxP αp βp γp
  refine ⟨c₇,c7,c₈,c8,?_⟩
  intro n k r pos H _ S ord scan walk l u K cap R lu up uK un Rn d D τ k₀ a e₀ s m U e ρ edge np d1 l1 Dp mp Up ep slack an
  let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let t := tC*n/(d^3*(log n)^5)
  let b := bC*n/(d^4*(log n)^5)
  have dp := zero_lt_one.trans_le d1
  have lp := zero_lt_one.trans_le l1
  have hp := div_pos dp np
  have tp : 0<t := by dsimp [t]; positivity
  have bp : 0<b := by dsimp [b]; positivity
  dsimp only
  intro low sqL sqU left right maxC prof seed ranks capU shift high cost₁ cost₂ jump margin var minQ
  have obs := original_deadline_bernstein r pos H S ord scan walk l u K cap R lu up uK (un.trans (Nat.le_succ _)) Rn τ ρ k₀ a t b e₀ s
    hp edge mp Up ep Dp tp bp slack an low sqL sqU left right maxC prof seed ranks capU shift high
  let z (c : H.ConnectedComponent) := (members M c).card
  let L₂ := M.slow.filter (fun v => r v=2)
  let N := ((L₂ \ S.val).card:ℝ)
  have signs := deadline_row_variance_signs z u R (L₂ \ S.val).card hp.le
  have uReal : (u:ℝ)≤n := Nat.cast_le.mpr un
  have RReal : (R:ℝ)≤n := Nat.cast_le.mpr Rn
  have expBound := pay (V:=(d/n)*u*∑ c,(z c:ℝ)^3) (W:=N*(R.choose 2:ℝ)*(d/n)^2) np d1 l1 (Nat.cast_nonneg u) uReal (Nat.cast_nonneg R) RReal
    signs.1 signs.2 Dp Up cost₁ cost₂ jump margin var minQ
  apply graph_deadline_complement r H S ord scan walk τ _ l u K cap (coin (d/n) edge.le)
  apply (obs.trans expBound).trans
  linarith only [exp_pos (-c₈*n/(d^4*(log n)^2))]

end GTAll.Service
