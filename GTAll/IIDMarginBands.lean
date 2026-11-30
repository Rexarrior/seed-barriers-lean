import GTAll.TypedBands
import GTAll.TypedCoefficients
import GTAll.TypedShortfall

namespace GTAll.TypedMargin
open Filter Set Finset MeasureTheory GTAll.ERCenter GTAll.Prescribed
set_option autoImplicit false

/-- Transfer from the original iid hypotheses to the exact numerical bands for
    the heterogeneous physical response, uniformly in the finite list. -/
theorem iid_bands (c C q ξ : ℝ) (cp : 0<c) (qp : 0<q) (xp : 0<ξ) :
    ∀ᶠ d : ℝ in atTop,∀ (n : ℕ) (_ : 0<n) (degree : Fin n → ℕ)
      (ν : Measure ℕ) [IsProbabilityMeasure ν],
      mean (fun i => (degree i:ℝ))=d → (∀ i,|(degree i:ℝ)-d|≤C*Real.sqrt d) →
      ν.real {0}=0 → ν.real {1}=(1-c/d)/d → q≤ν.real {2} →
      let v := mean (fun i => ((degree i:ℝ)-d)^2)/d
      let g := fun _ : Fin n => thresholdCDF ν
      ξ≤c+1-v →
      typedB degree d g=(c+1-v)/d+c*(v-1)/d^2 ∧
      typedK degree d g=(ν.real {2}-ν.real {1})*(mean (fun i => ((degree i).descFactorial 3:ℝ))/d) ∧
      Bands (ξ/2) ((|c|+1+C^2)+|c| *(C^2+1)) (q/32) 4 d (typedB degree d g) (typedK degree d g) := by
  filter_upwards [GTAll.Endpoints.degree_band C,eventually_ge_atTop (16:ℝ),eventually_ge_atTop (4*C^2),
    inverse_small 1 1 (by decide) _ (half_pos qp),inverse_small c 1 (by decide) _ (half_pos xp)] with d band big rootB massB err
  intro n hn degree ν _ avg envelope zero one two
  dsimp only
  let g := thresholdCDF ν
  let v := mean (fun i => ((degree i:ℝ)-d)^2)/d
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have dp : 0<d := by linarith
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have info := atom_data ν zero
  have data : ListData c C q d degree g := by
    refine ⟨fun i => ?_,avg,envelope,info.1,info.2.2.2.1,info.2.2.2.2.1,info.2.1.trans one,?_⟩
    · have lo := (band.2 (degree i) (envelope i)).1
      exact_mod_cast (show (0:ℝ)<degree i by linarith)
    · have delta := cdf_step ν 1
      simpa [g,GTAll.Rows.delta] using two.trans_eq delta.symm
  have eqB : typedB degree d (fun _ => g)=b degree d g := by
    simp only [typedB,b,moment,mul_sum]; congr 1; apply sum_congr rfl; intro i _; ring
  have eqK : typedK degree d (fun _ => g)=K degree d g := by
    simp only [typedK,K,moment,mul_sum]; apply sum_congr rfl; intro i _; ring
  have root : C*Real.sqrt d≤d/2 := by
    apply le_of_sq_le_sq _ (by positivity); rw [mul_pow,Real.sq_sqrt dp.le]
    nlinarith only [mul_le_mul_of_nonneg_right rootB dp.le]
  have small := (div_le_div_of_nonneg_right (sub_le_self (1:ℝ) (div_nonneg cp.le dp.le)) dp.le).trans
    (show 1/d≤q/2 by simpa using massB.le)
  have coeff := coefficient_bounds data qp big root small
  obtain ⟨v0,_,formula⟩ := variance_deficit data dp
  change 0≤v at v0
  change b degree d g=(c+1-v)/d+c*(v-1)/d^2 at formula
  intro deficit
  have eqM := (weighted_atoms degree d (fun _ => ν) (fun _ => zero)).2
  refine ⟨eqB.trans formula,eqM.trans ?_,?_⟩
  · unfold mean; rw [←sum_mul,Fintype.card_fin]; ring
  · rw [eqB,eqK]
    refine ⟨?_,(le_abs_self _).trans coeff.2.2.1,by convert coeff.1 using 1; ring,coeff.2.1⟩
    rw [formula]
    have h := (div_lt_iff₀ dp).mp (show c/d<ξ/2 by simpa using err)
    have cv := mul_nonneg cp.le v0
    have dv := mul_le_mul_of_nonneg_right deficit dp.le
    have alg : ξ/2/d≤(c+1-v)/d+c*(v-1)/d^2 ↔ (ξ/2)*d≤(c+1-v)*d+c*(v-1) := by
      constructor <;> intro H
      · convert mul_le_mul_of_nonneg_right H (sq_nonneg d) using 1 <;> field_simp <;> ring
      · convert div_le_div_of_nonneg_right H (sq_nonneg d) using 1 <;> field_simp <;> ring
    exact alg.mpr (by nlinarith only [h,cv,dv])

end GTAll.TypedMargin
