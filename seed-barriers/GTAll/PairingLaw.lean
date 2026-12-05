import GTAll.PairingCount
import Mathlib.Probability.Distributions.Uniform

namespace GTAll.Pairing

open Finset MeasureTheory

/-- Every target perfect matching has the same probability for every fixed initial
    state, under a uniform priority order. This is the even double factorial
    divided by the number of orders of all ends. -/
theorem pairing_probability {E σ : Type*} [DecidableEq E] [MeasurableSpace (List E)]
    [DiscreteMeasurableSpace (List E)] (reserve : σ → Finset E → E) (update : σ → E → E → σ)
    (valid : ∀ h S,S.Nonempty → reserve h S∈S) (k : ℕ) (h : σ)
    (S : Finset E) (f : E → E) (even : S.card=2*k) (mate : Mate S f) :
    let law := (PMF.uniformOfFinset (orders S) (card_pos.mp (by rw [orders_card]; exact Nat.factorial_pos _))).toMeasure
    law.real {l | ∀ e∈schedule reserve update k h l,f e.1=e.2} =
      (Nat.doubleFactorial (2*k):ℝ)/(2*k).factorial := by
  classical
  dsimp only
  rw [measureReal_def,PMF.toMeasure_uniformOfFinset_apply _ _ MeasurableSet.of_discrete,
    ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,orders_card,even]
  congr 2
  convert uniform_completion reserve update valid k h S f even mate using 1
  congr 1
  ext l; simp [compatible]

end GTAll.Pairing
