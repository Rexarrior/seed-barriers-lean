import GTAll.DeadlineActualWordBudget
import GTAll.DeadlineRectangleBernstein

namespace GTAll.Service
open Finset MeasureTheory GTAll.Revealment GTAll.Clocks Real
open Classical
local instance (priority := 2000) observerFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- Original law of (B,E), frozen at each exact environment and seed set,
with the actual four inequalities at τ and all four explicit finite tails.
All hypotheses below the model data are deterministic coefficient, margin,
or mask inequalities, independent of numerical clocks and unexposed edges. -/
theorem original_deadline_bernstein {n k : ℕ} (r : Vertex n → ℕ) (positive : ∀ v,0<r v)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k)
    (ord scan : Equiv.Perm (Vertex n)) (walk : H.ConnectedComponent → Vertex n → Equiv.Perm (Vertex n))
    (l u K cap R : ℕ) (lu : l≤u) (up : 0<u) (uK : u<K) (uf : u≤n+1) (room : R≤n)
    (τ : ℝ) (ρ : ℕ → ℝ) (k₀ a t b e₀ s : ℝ) {p m U e D : ℝ}
    (hp : 0<p) (h1 : p<1) (mp : 0<m) (vp : 0<U) (ep : 0<e) (Dp : 0<D) (tp : 0<t) (bp : 0<b)
    (slack : 2*a≤m) (an : 0≤a) :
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
    let P := (cube (fun _ : ↥I => p) (fun _ => ⟨hp,h1⟩)).prod (clockProduct n)
    let st (z : Bits ↥I × (Vertex n → ℝ)) := fullState (withDelay M z.2) order (liftFree I z.1) τ
    (∀ i<u,m≤ψ i) → prefixSum u l (fun i => ((ψ i)⁻¹)^2)≤U → prefixSum u u (fun i => ((ψ i)⁻¹)^2)≤U →
    prefixSum u l (fun i => (ψ i)⁻¹)+(e+2*a*U)≤τ → τ≤prefixSum u u (fun i => (ψ i)⁻¹)-(e+2*a*U) →
    (∀ c,(z c:ℝ)≤D) → (∀ h≤u,|(h:ℝ)+expectedMass M seeded p h-ρ h|≤e₀) →
    |((M.slow∩S.val).card:ℝ)-k₀|≤s → (∀ h≤u,0≤ρ h ∧ ρ h+(t+e₀)≤R) → ρ u+(t+e₀)≤cap →
    s+2*b+N*((p*R)^3/3+p^2*R/2)+(T-N)*p^2*(R:ℝ)^2/2+T*p^2*R*(t+e₀)≤a →
    ((L₃ \ S.val).card:ℝ)*(R.choose 3:ℝ)*p^3≤b/2 →
    P.real {z | ¬(l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (st z).history.length≤cap)} ≤
      (2*((u:ℝ)+1)*exp (-(t^2)/(2*(p*u*(∑ c,(z c:ℝ)^3)+D*t/3)))+
      (2*((R:ℝ)+1)*exp (-(b^2)/(2*(N*(R.choose 2:ℝ)*p^2+b/3)))+2*exp (-(3*b/16))))+
      4*exp (-min (e^2/(8*(4*U))) (e/(4*(2/m)))) := by
  let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let order := graphInitial r H S.val (labelOrder ord)
  let L₂ := M.slow.filter (fun v => r v=2)
  let ψ (h : ℕ) := k₀+(L₂.card:ℝ)*p^2*(ρ h)^2/2-h
  dsimp only
  intro low vL vU left right max profile seed ranks capU budget high
  have disc := rectangle_rank_bernstein M order u R cap (by simpa only [Fintype.card_fin] using room) (fun _ hv => (mem_filter.mp hv).2)
    ρ k₀ a t b e₀ s hp h1 Dp max tp bp profile seed ranks capU budget high
  exact (original_deadline_from_iid_rectangle r positive H S ord scan walk l u K cap lu up uK uf τ ψ hp h1 mp vp ep slack an low vL vU left right).trans
    (add_le_add_right disc _)

end GTAll.Service
