import GTAll.ConditionedHistories
import GTAll.WaitingCap
import GTAll.StoppedHistory

namespace GTAll.Enumeration
open Filter Asymptotics MeasureTheory Finset
open scoped Topology
set_option autoImplicit false

/-- Eventwise bounds are uniform in the chosen event, giving the usual
    supremum definition of total variation on the observed sigma-algebra. -/
noncomputable def totalVariationDistance {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) :=
  ⨆ A : {s : Set Ω // MeasurableSet s}, |P.real A.val-Q.real A.val|

theorem totalVariationDistance_le {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) {C : ℝ}
    (bound : ∀ A : Set Ω,MeasurableSet A → |P.real A-Q.real A|≤C) :
    totalVariationDistance P Q≤C := by
  haveI : Nonempty {s : Set Ω // MeasurableSet s} := ⟨⟨∅,MeasurableSet.empty⟩⟩
  apply ciSup_le; intro A; exact bound _ A.property

/-- The direct coupling even omits the additive d³/n in the manuscript's
    history bound. The cap 4m≤M follows from md/n→0 and growing degrees. -/
theorem history_limits {d : ℕ → ℝ} {m : ℕ → ℕ} (grows : Tendsto d atTop atTop)
    (early : Tendsto (fun n => (m n:ℝ)*d n/(n:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,1≤d n ∧ 0<n ∧ 4*(m n:ℝ)≤n*d n := by
  filter_upwards [early.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    grows.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop (1:ℕ)] with n sm d1 n1
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have cross := (div_lt_iff₀ np).mp sm
  have md := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (m n)) d1
  have nd := le_mul_of_one_le_right np.le d1
  exact ⟨d1,by omega,by linarith only [cross,md,nd]⟩

theorem distance_bigO {d δ : ℕ → ℝ} {m : ℕ → ℕ} (grows : Tendsto d atTop atTop)
    (nonneg : ∀ᶠ n in atTop,0≤δ n) (bound : ∀ᶠ n in atTop,δ n≤24*(m n:ℝ)*d n/(n:ℝ)) :
    δ=O[atTop](fun n => (m n:ℝ)*d n/(n:ℝ)+d n^3/n) := by
  apply IsBigO.of_bound 24
  filter_upwards [nonneg,bound,grows.eventually (eventually_ge_atTop (1:ℝ))] with n dp lim d1
  have d0 : 0≤d n := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg dp,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  nlinarith only [lim,show 0≤d n^3/(n:ℝ) by positivity,show 24*(m n:ℝ)*d n/(n:ℝ)=24*((m n:ℝ)*d n/n) by ring]

end GTAll.Enumeration
