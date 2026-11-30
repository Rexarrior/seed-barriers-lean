import GTAll.OriginalPhaseEnergy
import GTAll.RaceTrace
import GTAll.ClockDistinct

namespace GTAll.Service
open Finset MeasureTheory GTAll.Energy GTAll.Revealment GTAll.Clocks
open Classical
local instance normalizedPhaseMeasurable {n k : ℕ} : MeasurableSpace (ExactSeeds n k) := ⊤
local instance normalizedPhaseDiscrete {n k : ℕ} : DiscreteMeasurableSpace (ExactSeeds n k) := ⟨fun _ => trivial⟩
local instance (priority := 2000) normalizedFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 150000

private theorem normalized_energy_numerics {t α w p S₃ Λ K C B L n η : ℝ}
    (sn : 0≤S₃) (pn : 0≤p) (knn : 0≤K) (cn : 0≤C) (large : 1≤L^2)
    (cost : Λ≤C*K*L^2) (pref : α^2*p*S₃*K/w^2≤B) :
    2*(t*α/w)^2*((2:ℝ)^2*p*S₃*(Λ+K))+2*n^2*η≤8*t^2*B*(C+1)*L^2+2*n^2*η := by
  have total : Λ+K≤(C+1)*K*L^2 := by
    have k := mul_le_mul_of_nonneg_left large (knn)
    linarith only [cost,k]
  have factor : 0≤(8*t^2)*(α^2*p*S₃/w^2) := by positivity
  apply add_le_add_right
  calc 2*(t*α/w)^2*((2:ℝ)^2*p*S₃*(Λ+K)) = (8*t^2)*(α^2*p*S₃/w^2)*(Λ+K) := by ring
       _ ≤ (8*t^2)*(α^2*p*S₃/w^2)*((C+1)*K*L^2) := mul_le_mul_of_nonneg_left total factor
       _ = (8*t^2*(C+1)*L^2)*(α^2*p*S₃*K/w^2) := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left pref (by positivity : 0≤8*t^2*(C+1)*L^2)).trans_eq (by ring)

/-- A single finite bound for the actual phase. The inverse, both cap
conditions and the gain denominator are paid only on an inhabited mask.
Each integral on an empty mask is exactly zero at every clock realization. -/
theorem original_normalized_phase {n k : ℕ} (kn : k≤n) (r : Fin n → ℕ) (positive : ∀ v,0<r v)
    (H : SimpleGraph {v // r v=1}) [DecidableRel H.Adj] [DecidableEq H.ConnectedComponent]
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (cap K : ℕ) (τ p η t w α L C B : ℝ) (hp : 0<p) (half : p≤1/2)
    (ep : 0≤η) (large : 1≤L^2) (cn : 0≤C) (bn : 0≤B) (mask : ExactSeeds n k → Bool) :
    let M (s : Finset (Fin n)) := graphModel r H s (fun _ => 0) (labelOrder scan) (graphWalk r H walk) cap K (some τ)
    let order (s : ExactSeeds n k) := graphInitial r H s.val (labelOrder ord)
    let I := randomEdges (M ∅).slow
    let Q := (cube (fun _ : ↥I => p) (fun _ => ⟨hp,by linarith only [half]⟩)).prod (clockProduct n)
    let E (ω : Fin n → ℝ) := dirichlet (fun _ : ↥I => p) (fun b => ∫ s,
      if mask s then unitPhase t w (originalField (withDelay (M s.val) ω) (order s) (liftFree I b) τ p α)
      else 1 ∂fixedSeedLaw kn)
    let S₃ := ∑ j : H.ConnectedComponent,((members (M ∅) j).card:ℝ)^3
    let U := u₀ (M ∅) p
    let g := gain (M ∅) p
    let Λ := g*(cap+U*K)/(1-(1+U)*g)
    ((∃ s,mask s=true) → 0<cap ∧ 0≤τ ∧ 0<1-(1+U)*g ∧ Λ≤C*K*L^2 ∧
      α^2*p*S₃*K/w^2≤B ∧ ∀ j,(survivalFactor p (members (M ∅) j).card (2*K))⁻¹≤2) →
    (∀ s,mask s=true → Q.real {z | crossesCaps (withDelay (M s.val) z.2) (order s) (liftFree I z.1) τ}≤η) →
    (∫ ω,E ω ∂clockProduct n)≤(8*t^2*B*(C+1))*L^2+2*(n:ℝ)^2*η := by
  intro M order I Q E S₃ U g Λ paid failures
  letI : IsProbabilityMeasure (fixedSeedLaw kn) := by unfold fixedSeedLaw; infer_instance
  by_cases passes : ∃ s,mask s=true
  · obtain ⟨capPos,τn,margin,cost,pref,inverse⟩ := paid passes
    have time : ∀ᵐ ω ∂clockProduct n,∀ v,2≤r v → 0<ω v := (clocks_positive n).mono
      (fun ω pos v _ => pos v)
    have physical := (original_phase_energy (A:=2) (η:=η) kn r positive H ord scan walk cap K capPos τn hp half
      (clockProduct n) (fun v (ω : Fin n → ℝ) => ω v) (fun v => measurable_pi_apply v)
      time mask t w α).2.2 passes margin inverse failures
    have sn : 0≤S₃ := sum_nonneg (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)
    exact physical.trans (normalized_energy_numerics sn hp.le (Nat.cast_nonneg K) cn large cost pref)
  · have empty (s) : mask s=false := Bool.eq_false_iff.mpr (fun yes => passes ⟨s,yes⟩)
    have zero (ω : Fin n → ℝ) : E ω=0 := by simp [E,empty,constant_phase_zero]
    simp_rw [zero,integral_zero]
    positivity
end GTAll.Service
