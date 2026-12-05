import GTAll.SeededFieldIndex
import GTAll.JointSeedEnergy
import GTAll.PassingSeedEnergy
import GTAll.ClockMixture

namespace GTAll.Service
open Finset MeasureTheory ProbabilityTheory GTAll.Energy GTAll.Revealment
open Classical
variable {n a : ℕ} {Ω : Type*} [MeasurableSpace Ω]

local instance (priority := 2000) originalPhaseVertexEq : DecidableEq (Vertex n) :=
  (inferInstance : LinearOrder (Vertex n)).toDecidableEq

abbrev ExactSeeds (n a : ℕ) := {S // S∈GTAll.Clocks.seedOptions (V:=Vertex n) a}
local instance : MeasurableSpace (ExactSeeds n a) := ⊤
local instance : DiscreteMeasurableSpace (ExactSeeds n a) := ⟨fun _ => trivial⟩

noncomputable def fixedSeedLaw (ha : a≤n) : Measure (ExactSeeds n a) :=
  letI : Nonempty (ExactSeeds n a) := by
    obtain ⟨S,hS⟩ := GTAll.Clocks.seed_nonempty (V:=Vertex n) a (by simpa using ha)
    exact ⟨⟨S,hS⟩⟩
  (PMF.uniformOfFintype _).toMeasure

local instance (ha : a≤n) : IsProbabilityMeasure (fixedSeedLaw ha) := by
  unfold fixedSeedLaw; infer_instance

/-- Finite original-edge energy, including the mask, actual exact-budget
    uniform seed law, independent full delay vector, and centering at each
    delay realization. Empty masks have exactly zero energy. -/
theorem original_phase_energy (ha : a≤n) (r : Vertex n → ℕ) (positive : ∀ v,0<r v)
    (H : SimpleGraph {v // r v=1}) [DecidableRel H.Adj] [DecidableEq H.ConnectedComponent]
    (timeZero scan : Equiv.Perm (Vertex n)) (walk : H.ConnectedComponent → Vertex n → Equiv.Perm (Vertex n))
    (cap K : ℕ) (capPos : 0<cap) {τ p A η : ℝ} (nn : 0≤τ) (hp : 0<p) (half : p≤1/2)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (d : Vertex n → Ω → ℝ) (md : ∀ u,Measurable (d u))
    (delay : ∀ᵐ ω ∂μ,∀ u,2≤r u → 0<d u ω) (mask : ExactSeeds n a → Bool) (t w α : ℝ) :
    let M (s : Finset (Vertex n)) := graphModel r H s (fun _ => 0) (labelOrder scan) (graphWalk r H walk) cap K (some τ)
    let D (s : ExactSeeds n a) ω := withDelay (M s.val) (fun u => d u ω)
    let order (s : ExactSeeds n a) := graphInitial r H s.val (labelOrder timeZero)
    let I := randomEdges (M ∅).slow
    let S₃ := ∑ c : H.ConnectedComponent,((members (M ∅) c).card:ℝ)^3
    let Λ := gain (M ∅) p*(cap+u₀ (M ∅) p*K)/(1-(1+u₀ (M ∅) p)*gain (M ∅) p)
    let failures (s : ExactSeeds n a) := {z : Bits {e // e∈I} × Ω | crossesCaps (D s z.2) (order s) (liftFree I z.1) τ}
    let Z (b : Bits {e // e∈I}) (ω : Ω) := ∫ s,if mask s then unitPhase t w (originalField (D s ω) (order s) (liftFree I b) τ p α) else 1 ∂fixedSeedLaw ha
    let energy (ω : Ω) := dirichlet (fun _ => p) (fun b => Z b ω)
    let centered (ω : Ω) := dirichlet (fun _ => p) (fun b => Z b ω-meanC (fun _ => p) (fun x => Z x ω))
    let bound := 2*(t*α/w)^2*(A^2*p*S₃*(Λ+K))+2*(n:ℝ)^2*η
    (∀ ω,centered ω=energy ω) ∧
    ((∀ s,mask s=false) → ∀ ω,energy ω=0) ∧
    ((∃ s,mask s=true) → 0<1-(1+u₀ (M ∅) p)*gain (M ∅) p →
        (∀ c,(survivalFactor p (members (M ∅) c).card (2*K))⁻¹≤A) →
        (∀ s,mask s=true → ((cube (fun _ => p) (fun _ => ⟨hp,by linarith⟩)).prod μ).real (failures s)≤η) →
        (∫ ω,energy ω ∂μ)≤bound) := by
  dsimp only
  let M (s : Finset (Vertex n)) := graphModel r H s (fun _ => 0) (labelOrder scan) (graphWalk r H walk) cap K (some τ)
  let D (s : ExactSeeds n a) ω := withDelay (M s.val) (fun u => d u ω)
  let order (s : ExactSeeds n a) := graphInitial r H s.val (labelOrder timeZero)
  let I := randomEdges (M ∅).slow
  let φ (s : ExactSeeds n a) (b : Bits {e // e∈I}) (ω : Ω) : ℂ :=
    if mask s then unitPhase t w (originalField (D s ω) (order s) (liftFree I b) τ p α) else 1
  let S₃ := ∑ c : H.ConnectedComponent,((members (M ∅) c).card:ℝ)^3
  let Λ := gain (M ∅) p*(cap+u₀ (M ∅) p*K)/(1-(1+u₀ (M ∅) p)*gain (M ∅) p)
  let C := 2*(t*α/w)^2*(A^2*p*S₃*(Λ+K))+2*(n:ℝ)^2*η
  have h1 : p<1 := by linarith
  refine ⟨fun ω => dirichlet_centered _ _ _,?_,?_⟩
  · intro empty ω
    simp [empty,constant_phase_zero]
  · intro passes eps limit capBound
    have pd : ∀ᵐ ω ∂μ,∀ u,2≤r u → 0≤d u ω := delay.mono (fun ω h u hu => (h u hu).le)
    have m (s b) : Measurable (φ s b) := by
      cases eq : mask s with
      | false => simp [φ,eq]
      | true => simpa [φ,eq] using measurable_phase_field (M s.val) d md (order s) (liftFree I b) τ p α t w
    have unit (s b ω) : ‖φ s b ω‖≤1 := by cases eq : mask s <;> simp [φ,eq,unitPhase,Complex.norm_exp]
    have paid (s : ExactSeeds n a) (yes : mask s=true) :
        (∫ ω,dirichlet (fun _ => p) (fun b => φ s b ω) ∂μ)≤C := by
      simpa only [φ,yes,if_true] using original_seed_energy r positive H s.val timeZero scan walk cap K capPos
        nn hp h1 μ d md pd t w α eps limit (capBound s yes)
    obtain ⟨s₀,yes⟩ := passes
    have posC : 0≤C := (integral_nonneg (fun ω => sum_nonneg (fun e _ => mul_nonneg
      (mul_nonneg hp.le (sub_nonneg.mpr h1.le)) (sum_nonneg (fun b _ => mul_nonneg
        (mass_nonnegative _ (fun _ => ⟨hp,h1⟩) b) (sq_nonneg _)))))).trans (paid s₀ yes)
    apply joint_seed_energy (fixedSeedLaw ha) μ (fun _ => p) (fun _ => ⟨hp,h1⟩) φ m unit C
    intro s
    cases eq : mask s with
    | false => simpa [φ,eq,constant_phase_zero] using posC
    | true => exact paid s eq

end GTAll.Service
