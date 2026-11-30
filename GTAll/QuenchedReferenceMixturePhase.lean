import GTAll.QuenchedCompletedReferenceClockInvariant
import GTAll.QuenchedExactPrivateSeeds
import GTAll.ReferenceOrderWeakLaw
import GTAll.AnnealedPermutationBudgets

namespace GTAll.Service
open Finset MeasureTheory ProbabilityTheory GTAll.Quenched GTAll.Energy GTAll.Marks GTAll.Clocks
open GTAll.ERCenter GTAll.SeedCoupling GTAll.Revealment
open Classical
local instance mixturePhaseExactSpace {n k : ℕ} : MeasurableSpace (ExactSeeds n k) := ⊤
local instance mixturePhaseExactDiscrete {n k : ℕ} : DiscreteMeasurableSpace (ExactSeeds n k) := ⟨fun _ => trivial⟩
local instance mixturePhaseSetSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance mixturePhaseSetDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
local instance mixturePhaseOrdSpace {n : ℕ} : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance mixturePhaseOrdDiscrete {n : ℕ} : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩
local instance (priority := 2000) mixturePhaseFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 1000000
attribute [local irreducible] wordReferenceLaw physicalWord ordinaryMass expectedMass members orderMixture

/-- Exact seed integration in the Fourier coefficient of an order mixture,
including budgets zero and n. -/
theorem exact_seed_characteristic_mixture {n k : ℕ} (kn : k≤n)
    (law : Finset (Fin n) → ProbabilityMeasure ℝ) (t : ℝ) :
    let U := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
    let seed := imageSet (prefixTemplate (⟨k,Nat.lt_succ_of_le kn⟩ : Fin (n+1)))
    (∫ S : ExactSeeds n k,charFun (law S.val : Measure ℝ) t ∂fixedSeedLaw kn)=
      charFun (orderMixture U (fun π => law (seed π)) : Measure ℝ) t := by
  intro U seed
  let F (s : Finset (Fin n)) := charFun (law s : Measure ℝ) t
  have push : (∫ S : ExactSeeds n k,F S.val ∂fixedSeedLaw kn)=∫ π,F (seed π) ∂U := by
    have first := integral_map (μ:=fixedSeedLaw kn) (measurable_of_countable (fun S : ExactSeeds n k => S.val)).aemeasurable
      (measurable_of_countable F).aestronglyMeasurable
    have second := integral_map (μ:=U) (measurable_of_countable seed).aemeasurable (measurable_of_countable F).aestronglyMeasurable
    rw [actual_private_seed_measure kn] at first
    have id : U.map seed=seeds k (by simpa using kn) := by
      let j : Fin (n+1) := ⟨k,Nat.lt_succ_of_le kn⟩
      simpa only [U,seed,prefix_template_card] using uniform_image (prefixTemplate j)
    rw [id] at second
    exact first.symm.trans second
  refine push.trans ?_
  let κ : Kernel (Equiv.Perm (Fin n)) ℝ := ⟨fun π => (law (seed π) : Measure ℝ),measurable_of_countable _⟩
  letI : IsMarkovKernel κ := ⟨fun π => (law (seed π)).prop⟩
  let f (x : ℝ) := Complex.exp ((t:ℂ)*x*Complex.I)
  have fc : Continuous f := Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have int : Integrable f (κ ∘ₘ U) := (integrable_const (1:ℝ)).mono' fc.aestronglyMeasurable
    (.of_forall (fun x => by simp [f,Complex.norm_exp]))
  simp only [F,charFun_apply_real]
  unfold orderMixture
  change (∫ π,∫ x,f x ∂κ π ∂U)=∫ x,f x ∂(κ ∘ₘ U)
  rw [Measure.comp_eq_comp_const_apply] at int ⊢
  exact (Kernel.integral_comp int).symm

/-- The completed field of the physical capped exploration at every fixed
duration vector and an independent exact seed has the conditional
characteristic function used by the original reference limit. -/
theorem actual_capped_reference_mixture_phase {n k : ℕ} (kn : k≤n) (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (cap K h : ℕ) (τ α p t : ℝ) (p1 : p≤1) (E : Fin n → ℝ) :
    let M (S : Finset (Fin n)) := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let D := randomEdges (univ.filter (fun v => 2≤r v))
    let J := PhysicalCell (Fin n) K (Fintype.card (Fin n))
    let P := Measure.pi (fun _ : ↥D ⊕ J => coin p p1)
    let X (S : Finset (Fin n)) (x : Bits (↥D ⊕ J)) :=
      let A := through (withDelay (withCaps (M S) cap K) E) τ
      let s := initial (graphInitial r H S (labelOrder ord)) ∅
      let word := physicalWord A (liftFree D (fun i => x (.inl i))) K (Fintype.card (Fin n)) s (fun i => x (.inr i))
      α*((ordinaryMass (fun i => (members (M S) i).card) s.seen K (wordColumns (M S) word) h:ℝ)-expectedMass (M S) s.seen p h)
    let U := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
    let seed := imageSet (prefixTemplate (⟨k,Nat.lt_succ_of_le kn⟩ : Fin (n+1)))
    let law (S : Finset (Fin n)) := wordReferenceLaw r H S (fun _ => 0) ord scan walk K h p p1 α
    (∫ S : ExactSeeds n k,∫ x,unitPhase t 1 (X S.val x) ∂P ∂fixedSeedLaw kn)=
      charFun (orderMixture U (fun π => law (seed π)) : Measure ℝ) t := by
  intro M D J P X U seed law
  refine Eq.trans ?_ (exact_seed_characteristic_mixture kn law t)
  apply integral_congr_ae
  refine .of_forall (fun S => ?_)
  have eq : P.map (X S.val)=(law S.val : Measure ℝ) :=
    actual_capped_reference_independent_of_clock r H S.val ord scan walk cap K h τ α p p1 E
  change (∫ x,unitPhase t 1 (X S.val x) ∂P)=charFun (law S.val : Measure ℝ) t
  rw [←eq,charFun_apply_real,integral_map (measurable_of_countable _).aemeasurable
    (show Continuous (fun x : ℝ => Complex.exp ((t:ℂ)*x*Complex.I)) from
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable]
  simp only [unitPhase,div_one,Complex.ofReal_mul]
end GTAll.Service
