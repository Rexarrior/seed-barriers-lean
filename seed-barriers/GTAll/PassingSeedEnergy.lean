import GTAll.DelayAverage
import GTAll.FrozenEnergy
import GTAll.MeasurableEnergy
import GTAll.OriginalEnergyContraction

namespace GTAll.Service
open Finset MeasureTheory GTAll.Revealment GTAll.Energy
open Classical
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

local instance (priority := 2000) passingEnergyVertexEq : DecidableEq (Vertex n) :=
  (inferInstance : LinearOrder (Vertex n)).toDecidableEq

/-- Energy of the phase for one fixed passing seed set in the original graph.
    The cap premise integrates the complete vector of delays jointly with
    all original unfixed edge bits. -/
theorem original_seed_energy (r : Vertex n → ℕ) (positive : ∀ v,0<r v)
    (H : SimpleGraph {v // r v=1}) [DecidableRel H.Adj] [DecidableEq H.ConnectedComponent]
    (S : Finset (Vertex n)) (timeZero scan : Equiv.Perm (Vertex n))
    (walk : H.ConnectedComponent → Vertex n → Equiv.Perm (Vertex n))
    (cap K : ℕ) (capPos : 0<cap) {τ p A η : ℝ} (nn : 0≤τ) (hp : 0<p) (h1 : p<1)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (d : Vertex n → Ω → ℝ) (md : ∀ u,Measurable (d u))
    (delay : ∀ᵐ ω ∂μ,∀ u,2≤r u → 0≤d u ω) (t w α : ℝ) :
    let M := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) cap K (some τ)
    let D := fun ω => withDelay M (fun u => d u ω)
    let order := graphInitial r H S (labelOrder timeZero)
    let I := randomEdges M.slow
    let S₃ := ∑ c : H.ConnectedComponent,((members M c).card:ℝ)^3
    let Λ := gain M p*(cap+u₀ M p*K)/(1-(1+u₀ M p)*gain M p)
    let failure := {z : Bits {e // e∈I} × Ω | crossesCaps (D z.2) order (liftFree I z.1) τ}
    0<1-(1+u₀ M p)*gain M p →
    (∀ c,(survivalFactor p (members M c).card (2*K))⁻¹≤A) →
    ((cube (fun _ => p) (fun _ => ⟨hp,h1⟩)).prod μ).real failure ≤ η →
    (∫ ω,dirichlet (fun _ => p) (fun b => unitPhase t w (originalField (D ω) order (liftFree I b) τ p α)) ∂μ) ≤
      2*(t*α/w)^2*(A^2*p*S₃*(Λ+K))+2*(n:ℝ)^2*η := by
  dsimp only
  intro eps limit physical
  let M := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) cap K (some τ)
  let D := fun ω => withDelay M (fun u => d u ω)
  let order := graphInitial r H S (labelOrder timeZero)
  let I := randomEdges M.slow
  let geom (ω) : Geometry (D ω) := by
    constructor
    · intro v hv
      have bound : 2≤r v := (mem_filter.mp hv).2
      simp [D,M,withDelay,graphModel,ordinaryComponent,show r v ≠ 1 by omega]
    · intro c root v; simp [D,M,withDelay,graphModel,graphWalk,labelOrder_covers]
    · intro c root; exact (labelOrder_unique (walk c root)).filter _
  have uniq := graph_initial_nodup r H S (labelOrder timeZero) (labelOrder_unique _)
  have fixed : ∀ a∈order,M.component a.2=some a.1 := by
    rintro ⟨c,u⟩ h; exact ((graph_initial_mem r H S _ u c).mp h).2.1
  have complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order := by
    rintro ⟨c,u⟩ h v hv
    exact (graph_initial_mem r H S _ v c).mpr ⟨labelOrder_covers _ _,hv,((graph_initial_mem r H S _ u c).mp h).2.2⟩
  have partition (v : Vertex n) : M.component v=none ↔ v∈M.slow := by
    have pos := positive v
    by_cases one : r v=1 <;> simp [M,graphModel,ordinaryComponent,one]; omega
  let φ (b : Bits {e // e∈I}) ω := unitPhase t w (originalField (D ω) order (liftFree I b) τ p α)
  let failure := {z : Bits {e // e∈I} × Ω | crossesCaps (D z.2) order (liftFree I z.1) τ}
  have unit b ω : ‖φ b ω‖≤1 := by simp [φ,unitPhase,Complex.norm_exp]
  let S₃ := ∑ c : H.ConnectedComponent,((members M c).card:ℝ)^3
  let Λ := gain M p*(cap+u₀ M p*K)/(1-(1+u₀ M p)*gain M p)
  have bound := integrated_cap_energy (main:=2*(t*α/w)^2*(A^2*p*S₃*(Λ+K))) M.slow μ hp h1 failure (measurable_cap_failure M d md order τ) physical φ
    (fun b => measurable_phase_field M d md order (liftFree I b) τ p α t w) unit
  simp only [Fintype.card_fin] at bound
  apply bound
  filter_upwards [delay] with ω hω
  exact frozen_phase_energy (D ω) (geom ω) order uniq fixed complete (labelOrder_covers scan) partition
    (fun _ hu => (mem_filter.mp hu).2) capPos (fun u hu => hω u (mem_filter.mp hu).2) τ nn rfl hp h1 eps limit t w α

end GTAll.Service
