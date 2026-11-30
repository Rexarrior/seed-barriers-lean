import GTAll.QuenchedCompletedReferenceClockInvariant
import GTAll.PhaseEnergy
import GTAll.OriginalPhaseEnergy
namespace GTAll.Service
open Finset MeasureTheory GTAll.Energy GTAll.Marks GTAll.Clocks GTAll.Quenched GTAll.Revealment
open Classical
local instance maskedRefSeedMeas {n k : ℕ} : MeasurableSpace (ExactSeeds n k) := ⊤
local instance maskedRefSeedDisc {n k : ℕ} : DiscreteMeasurableSpace (ExactSeeds n k) := ⟨fun _ => trivial⟩
local instance (priority := 2000) maskedRefFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 1150000
attribute [local irreducible] physicalWord wordReferenceLaw ordinaryMass expectedMass members

/-- At fixed observed environment and numerical delays, the private-seed
average of the masked completed physical phase has the same deterministic
value for every delay vector. The comparison to the unmasked reference
on the good environment costs twice the actual conditional mask failure. -/
theorem masked_capped_reference_frozen_mean {n k : ℕ} (kn : k≤n) (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (cap K h : ℕ) (τ α p t : ℝ) (p1 : p≤1)
    (mask : ExactSeeds n k → Bool) (good : Bool) (valid : ∀ S,mask S=true → good=true) :
    let M (S : ExactSeeds n k) := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let D := randomEdges (univ.filter (fun v => 2≤r v))
    let J := PhysicalCell (Fin n) K (Fintype.card (Fin n))
    let P := Measure.pi (fun _ : ↥D ⊕ J => coin p p1)
    let σ := fixedSeedLaw kn
    let X (E : Fin n → ℝ) (S : ExactSeeds n k) (x : Bits (↥D ⊕ J)) :=
      let A := through (withDelay (withCaps (M S) cap K) E) τ
      let s := initial (graphInitial r H S.val (labelOrder ord)) ∅
      let word := physicalWord A (liftFree D (fun i => x (.inl i))) K (Fintype.card (Fin n)) s (fun i => x (.inr i))
      α*((ordinaryMass (fun i => (members (M S) i).card) s.seen K (wordColumns (M S) word) h:ℝ)-expectedMass (M S) s.seen p h)
    let χ (S : ExactSeeds n k) := charFun (wordReferenceLaw r H S.val (fun _ => 0) ord scan walk K h p p1 α : Measure ℝ) t
    let m := ∫ S,if mask S then χ S else 1 ∂σ
    (∀ E : Fin n → ℝ,(∫ S,∫ x,unitPhase t 1 (if mask S then X E S x else 0) ∂P ∂σ)=m) ∧
      ‖m-(if good then ∫ S,χ S ∂σ else 1)‖≤2*σ.real {S | mask S=false} := by
  intro M D J P σ X χ m
  haveI : IsProbabilityMeasure σ := by dsimp only [σ,fixedSeedLaw]; infer_instance
  have coeff (E : Fin n → ℝ) (S : ExactSeeds n k) :
      (∫ x,unitPhase t 1 (X E S x) ∂P)=χ S := by
    have eq : P.map (X E S)=(wordReferenceLaw r H S.val (fun _ => 0) ord scan walk K h p p1 α : Measure ℝ) :=
      actual_capped_reference_independent_of_clock r H S.val ord scan walk cap K h τ α p p1 E
    dsimp only [χ]
    rw [←eq,charFun_apply_real,integral_map (measurable_of_countable _).aemeasurable
      (show Continuous (fun x : ℝ => Complex.exp ((t:ℂ)*x*Complex.I)) from
        Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable]
    simp only [unitPhase,div_one,Complex.ofReal_mul]
  constructor
  · intro E
    apply integral_congr_ae
    refine .of_forall (fun S => ?_)
    cases h : mask S with
    | true => simpa only [h,if_true] using coeff E S
    | false => simp [h,unitPhase]
  · cases hg : good with
    | false =>
      have fail (S) : mask S=false := by
        cases h : mask S with
        | false => rfl
        | true => exact Bool.noConfusion ((valid S h).symm.trans hg)
      simp [m,fail]
    | true =>
      simp only [if_true]
      let A := {S | mask S=false}
      let tag := A.indicator (fun _ => (1:ℝ))
      let f S := if mask S then χ S else 1
      have point S : ‖f S-χ S‖≤2*tag S := by
        cases hit : mask S with
        | true =>
          have no : S∉A := fun bad => Bool.noConfusion (hit.symm.trans bad)
          simp only [f,hit,if_true,sub_self,norm_zero,tag,Set.indicator_of_not_mem no,mul_zero,le_refl]
        | false =>
          have yes : S∈A := hit
          rw [show tag S=1 from Set.indicator_of_mem yes _,mul_one]
          have bd : ‖χ S‖≤1 := by
            simpa only [χ] using norm_charFun_le_one (μ:=(wordReferenceLaw r H S.val (fun _ => 0) ord scan walk K h p p1 α : Measure ℝ)) t
          have cap := (norm_sub_le (1:ℂ) (χ S)).trans (add_le_add_left bd _)
          norm_num at cap
          simpa only [f,hit,Bool.false_eq_true,if_false] using cap
      have avg := integral_mono (μ:=σ) Integrable.of_finite Integrable.of_finite point
      have id : (∫ S,tag S ∂σ)=σ.real A := integral_indicator_one MeasurableSet.of_discrete
      rw [integral_const_mul,id] at avg
      have norm := (norm_integral_le_integral_norm (fun S => f S-χ S) (μ:=σ)).trans avg
      rw [integral_sub Integrable.of_finite Integrable.of_finite] at norm
      exact norm
end GTAll.Service
