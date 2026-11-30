import GTAll.ConditionalTerminalMoments
namespace GTAll.ERCenter
open MeasureTheory Set GTAll.Marks GTAll.Clocks
open scoped Classical symmDiff

/-- Two private trials use independent exact seeds but share their original
graph, thresholds and any auxiliary state used to choose the comparison
event. A single mismatched seed is paid at most twice in the joint law. -/
theorem frozen_two_original_trials_comparison {n : ℕ} (k : Fin (n+1)) (h : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n → ℕ)
    (test : Set (Finset (Fin n))) :
    letI : MeasurableSpace (Finset (Fin n)) := ⊤
    letI : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
    let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
    let A := {S | h≤(closure G r S).card}
    |(σ.prod σ).real (A ×ˢ A)-(σ.prod σ).real (test ×ˢ test)|≤2*σ.real (A ∆ test) := by
  intro σ A
  letI : MeasurableSpace (Finset (Fin n)) := ⊤
  letI : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
  rw [measureReal_prod_prod,measureReal_prod_prod]
  let a := σ.real A
  let b := σ.real test
  have near : |a-b|≤σ.real (A ∆ test) :=
    abs_measureReal_sub_le_measureReal_symmDiff MeasurableSet.of_discrete.nullMeasurableSet MeasurableSet.of_discrete.nullMeasurableSet
  have nn : 0≤a+b := add_nonneg measureReal_nonneg measureReal_nonneg
  have cap : a+b≤2 := by linarith only [show a≤1 from measureReal_le_one,show b≤1 from measureReal_le_one]
  change |a*a-b*b|≤_
  rw [show a*a-b*b=(a-b)*(a+b) by ring,abs_mul,abs_of_nonneg nn,mul_comm]
  exact mul_le_mul cap near (abs_nonneg _) (by norm_num)

end GTAll.ERCenter
