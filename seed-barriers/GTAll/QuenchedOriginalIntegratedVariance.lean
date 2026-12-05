import GTAll.QuenchedExactPrivateLaw
import GTAll.QuenchedOriginalPhaseVariance
import GTAll.QuenchedPhaseVarianceIntegral
namespace GTAll.Service
open Finset Set MeasureTheory GTAll.Energy GTAll.Clocks GTAll.Revealment GTAll.Quenched
open Classical
local instance (priority := 2000) originalIntegratedFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
local instance integratedExactMeas {n k : ℕ} : MeasurableSpace (ExactSeeds n k) := ⊤
local instance integratedExactDisc {n k : ℕ} : DiscreteMeasurableSpace (ExactSeeds n k) := ⟨fun _ => trivial⟩
local instance integratedFinsetMeas {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance integratedFinsetDisc {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
set_option maxHeartbeats 1500000

/-- The variance of the uncapped phase on a fixed original observed
graph, integrated over its independent physical clocks. The same
exact-size private seed average occurs in both variance and energy.
Only exact passing sets require the two-cap joint probability bound. -/
theorem original_clock_integrated_variance {n k : ℕ} (kn : k≤n) (r : Fin n → ℕ) (pos : ∀ v,0<r v)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent]
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (cap K : ℕ) (τ : ℝ) (mask : ExactSeeds n k → Bool) {p D η : ℝ} (hp : 0<p) (h1 : p<1)
    (Dn : 0≤D) (en : 0≤η) (size : (∃ S,mask S=true) → ∀ c,((ordinaryBlock r H c).card:ℝ)≤D)
    (t w α : ℝ) (m : ℕ) (mp : 0<m) :
    let M (S : Finset (Fin n)) := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) cap K (some τ)
    let order S := graphInitial r H S (labelOrder ord)
    let I := randomEdges (M ∅).slow
    let Q := cube (fun _ : ↥I => p) (fun _ => ⟨hp,h1⟩)
    let μ := clockProduct n
    let Z b ω := ∫ S : ExactSeeds n k,if mask S then
      unitPhase t w (originalField (withDelay (M S.val) ω) (order S.val) (liftFree I b) τ p α) else 1 ∂fixedSeedLaw kn
    let γ := (k:ℝ)/n
    (∀ S : ExactSeeds n k,mask S=true → (Q.prod μ).real {z |
      crossesCaps (withDelay (M S.val) z.2) (order S.val) (liftFree I z.1) τ}≤η) →
    Integrable (fun ω => varianceC (fun _ : ↥I => p) (fun b => Z b ω)) μ ∧
    (∫ ω,varianceC (fun _ : ↥I => p) (fun b => Z b ω) ∂μ)≤
      m*(m+1:ℝ)*(2*(γ+(cap.choose 2:ℝ)*p^2)+D*(γ+K*p))+8*η+
      (∫ ω,dirichlet (fun _ : ↥I => p) (fun b => Z b ω) ∂μ)/(m+1) := by
  intro M order I Q μ Z γ perSeed
  let pass (S : Finset (Fin n)) := if h : S∈seedOptions (V:=Fin n) k then mask ⟨S,h⟩ else false
  have exactPass (S : ExactSeeds n k) : pass S.val=mask S := by simp only [pass,dif_pos S.property]
  have fromPass {S : Finset (Fin n)} (yes : pass S=true) : ∃ s : ExactSeeds n k,s.val=S ∧ mask s=true := by
    by_cases h : S∈seedOptions (V:=Fin n) k
    · exact ⟨⟨S,h⟩,rfl,by simpa only [pass,dif_pos h] using yes⟩
    · simp only [pass,dif_neg h,Bool.false_eq_true] at yes
  let φ (S : Finset (Fin n)) (b : Bits ↥I) (ω : Fin n → ℝ) := if pass S then
    unitPhase t w (originalField (withDelay (M S) ω) (order S) (liftFree I b) τ p α) else 1
  let σ := seeds k (by simpa using kn : k≤Fintype.card (Fin n))
  have idZ b ω : (∫ S,φ S b ω ∂σ)=Z b ω := by
    rw [original_private_seed_integral kn]
    simp only [Z,φ,exactPass]
  have meas (S b) : Measurable (φ S b) := by
    cases h : pass S with
    | false => simp [φ,h]
    | true =>
      simpa only [φ,h,eq_self,if_true] using (measurable_phase_field (M S)
        (fun v (ω : Fin n → ℝ) => ω v) (fun v => measurable_pi_apply v) (order S) (liftFree I b) τ p α t w)
  have zm b : Measurable (Z b) := by
    change Measurable (fun ω => Z b ω)
    simp_rw [←idZ b,integral_fintype _ Integrable.of_finite]
    exact Finset.measurable_sum _ (fun S _ => (meas S b).const_smul _)
  have norm b ω : ‖Z b ω‖≤1 := by
    rw [←idZ]
    apply (norm_integral_le_integral_norm _).trans
    apply (integral_mono Integrable.of_finite (integrable_const (1:ℝ)) (fun S => ?_)).trans_eq (by simp)
    cases h : pass S <;> simp [φ,h,unitPhase,Complex.norm_exp]
  let E (S : Finset (Fin n)) := {z : Bits ↥I × (Fin n → ℝ) | pass S=true ∧
    crossesCaps (withDelay (M S) z.2) (order S) (liftFree I z.1) τ}
  have emptyE S (no : pass S=false) : E S=∅ := by ext z; simp [E,no]
  have goodE S (yes : pass S=true) : E S={z | crossesCaps (withDelay (M S) z.2) (order S) (liftFree I z.1) τ} := by
    ext z; simp [E,yes]
  have em S : MeasurableSet (E S) := by
    cases h : pass S with
    | false => rw [emptyE S h]; exact MeasurableSet.empty
    | true =>
      rw [goodE S h]
      exact measurable_cap_failure (M S) (fun v (ω : Fin n → ℝ) => ω v) (fun v => measurable_pi_apply v) (order S) τ
  have bound S : (Q.prod μ).real (E S)≤η := by
    cases h : pass S with
    | false => simpa only [emptyE S h,measureReal_empty] using en
    | true =>
      obtain ⟨s,eq,yes⟩ := fromPass h
      rw [goodE S h,←eq]
      exact perSeed s yes
  apply delay_integrated_phase_variance (fun _ : ↥I => p) (fun _ => ⟨hp,h1⟩) σ μ Z zm norm E em m bound
  intro ω
  have size' : (∃ S,pass S=true) → ∀ c,((ordinaryBlock r H c).card:ℝ)≤D := by
    rintro ⟨S,h⟩
    obtain ⟨s,_,hs⟩ := fromPass h
    exact size ⟨s,hs⟩
  have b := original_graph_phase_variance r pos H ω ord scan walk cap K τ k (by simpa using kn)
    pass hp h1 Dn size' t w α m mp
  change varianceC _ (fun b => ∫ S,φ S b ω ∂σ)≤
    m*(m+1:ℝ)*(2*(γ+(cap.choose 2:ℝ)*p^2)+D*(γ+K*p))+
      8*(σ.prod Q).real {z : Finset (Fin n) × Bits ↥I | (z.2,ω)∈E z.1}+
      dirichlet _ (fun b => ∫ S,φ S b ω ∂σ)/(m+1) at b
  simpa only [idZ] using b
end GTAll.Service
