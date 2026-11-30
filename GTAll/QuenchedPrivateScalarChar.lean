import GTAll.QuenchedPhysicalSeedKernel
import GTAll.QuenchedExactPrivateSeeds
import GTAll.QuenchedFrozenOriginalFourier
import GTAll.QuenchedMaskedReferenceMean
namespace GTAll.Service
open MeasureTheory Complex GTAll.ERCenter GTAll.Energy GTAll.Clocks GTAll.Quenched GTAll.Revealment
open Classical
attribute [local instance 2000] frozenFourierFinEq
attribute [local instance] fourierExactMeas fourierExactDisc errorSeedSpace errorSeedDiscrete

/-- The characteristic function of the actual private-seed kernel, with
the shared sample held fixed, as a uniform average over exact-size seeds. -/
theorem shared_observable_char_exact_seed {W : Type*} [MeasurableSpace W] {n : ℕ}
    (k : Fin (n+1)) (F : W × Finset (Fin n) → ℝ) (mf : Measurable F) (z : W) (t : ℝ) :
    charFun ((seedObservableKernel k F mf) z) t=
      ∫ S : ExactSeeds n k.val,unitPhase t 1 (F (z,S.val)) ∂fixedSeedLaw (Nat.le_of_lt_succ k.isLt) := by
  let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
  let g (x : ℝ) := Complex.exp ((t:ℂ)*x*Complex.I)
  have mg : Continuous g := Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  rw [charFun_apply_real]
  change (∫ x,g x ∂σ.map (fun S => F (z,S)))=_
  rw [integral_map (measurable_of_countable _).aemeasurable mg.aestronglyMeasurable]
  dsimp only [σ]
  rw [←actual_private_seed_measure (Nat.le_of_lt_succ k.isLt)]
  rw [integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  simp only [g,unitPhase,div_one,Complex.ofReal_mul]

theorem phase_of_normalized_mask (pass : Prop) [Decidable pass] (t w X : ℝ) :
    unitPhase t 1 (if pass then X/w else 0)=(if pass then unitPhase t w X else 1) := by
  by_cases yes : pass
  · simp only [yes,if_true,unitPhase,div_one,mul_div_assoc]
  · simp [yes,unitPhase]
end GTAll.Service
