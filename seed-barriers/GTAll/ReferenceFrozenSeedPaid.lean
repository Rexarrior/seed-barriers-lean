import GTAll.ReferenceFrozenMaskFailure
namespace GTAll.Service
open MeasureTheory Finset Real GTAll.Quenched GTAll.Clocks GTAll.Path
open Classical
attribute [local instance] frozenMaskSeedSpace frozenMaskSeedDiscrete frozenMaskFinEq
attribute [local irreducible] manuscriptDeadlineMask ordinaryPower ordinaryBlock profileError graphInitial graphModel graphWalk seeds running
set_option maxHeartbeats 550000

/-- Charge the seed count before substituting the dependent observed graph
into the original profile event. The profile probability remains unchanged. -/
theorem seed_paid_frozen_mask_failure {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (k : ℕ) (kn : k≤n) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (d c q B C_A a₀ C C_m kH : ℝ) :
    let p := d/n
    let ℓ := log n
    let h₀ := B*n/d^4
    let A₀ := h₀/ℓ^5
    let L := univ.filter (fun v => 2≤r v)
    let M₁ := ((univ.filter (fun v => r v=1)).card:ℝ)
    let M₂ := ((univ.filter (fun v => r v=2)).card:ℝ)
    let M (S : Finset (Fin n)) := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order (S : Finset (Fin n)) := graphInitial r H S (labelOrder ord)
    let σ := seeds (V:=Fin n) k (by simpa only [Fintype.card_fin] using kn)
    H∈earlyEnvironmentGate r c d q C_A →
    |M₁-n*((1-c/d)/d)|≤a₀*n/(C*d^2*ℓ^2) → |ordinaryPower H 2/n-1/c|≤a₀/ℓ^2 →
    |M₂/(n*q)-1|≤a₀/ℓ^2 → |(k:ℝ)-kH|≤A₀/C_m →
    ∀ ε : ℝ,σ.real {S | A₀/C_m≤|((L∩S).card:ℝ)-(k:ℝ)*L.card/n|}≤ε →
    σ.real {S | ¬manuscriptDeadlineMask (M S) (order S) c d q B C_A a₀ C C_m kH}≤
      ε+σ.real {S | d*A₀/C_m≤running (profileError (ordinaryBlock r H) p ((k:ℝ)/n) S) ⌊h₀⌋₊} := by
  intro p ℓ h₀ A₀ L M₁ M₂ M order σ gate l₁ sus l₂ center ε counted
  have raw := original_frozen_mask_failure r H k kn ord scan walk d c q B C_A a₀ C C_m kH gate l₁ sus l₂ center
  exact raw.trans (add_le_add_right counted _)
end GTAll.Service
