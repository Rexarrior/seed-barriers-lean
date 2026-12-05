import GTAll.ReferenceEmpiricalLabelMass

namespace GTAll.Quenched
open MeasureTheory Finset Filter Topology GTAll.Marks

/-- Original joint coefficient limits on the very same labels and original
undirected graph; q₂ may oscillate. No independence between coefficients is used. -/
theorem original_empirical_coefficients {d : ℕ → ℝ} {c qmin : ℝ} (cp : 0<c) (qp : 0<qmin)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2}) {ε : ℝ} (ep : 0<ε) :
    let P (n : ℕ) := (Measure.pi (fun _ : Fin n => ν n)).prod (Measure.pi (fun _ : Address n (Fin n) => μ n))
    let X (n j : ℕ) (z : (Fin n → ℕ) × (Address n (Fin n) → Bool)) := ordinaryPower ((graph z.2).induce {v | z.1 v=1}) j
    let Y (n : ℕ) (z : (Fin n → ℕ) × (Address n (Fin n) → Bool)) := ((univ.filter (fun i => z.1 i=2)).card:ℝ)/(n*(ν n).real {2})
    Tendsto (fun n => (P n).real {z | (ε≤|X n 2 z/n-1/c| ∨ ε≤|X n 3 z/(n*(d n)^2)-1/c^3|) ∨ ε≤|Y n z-1|}) atTop (𝓝 0) := by
  intro P X Y
  let A n := {z | ε≤|X n 2 z/n-1/c| ∨ ε≤|X n 3 z/(n*(d n)^2)-1/c^3|}
  let D n := {z | ε≤|Y n z-1|}
  let v := ε^2/(2*(1+ε/3))
  have vp : 0<v := by dsimp [v]; positivity
  have grow := (tendsto_const_mul_atTop_of_pos (mul_pos vp qp)).mpr (tendsto_natCast_atTop_atTop (R:=ℝ))
  have vanish := (Real.tendsto_exp_neg_atTop_nhds_zero.comp grow).const_mul 2
  rw [mul_zero] at vanish
  have main : Tendsto (fun n => (P n).real (A n)) atTop (𝓝 0) :=
    original_component_convergences cp pos lower upper ν μ label edge ep
  have bound := main.add vanish
  rw [zero_add] at bound
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ bound
  filter_upwards [two,eventually_gt_atTop (0:ℕ)] with n q nz
  change (P n).real (A n∪D n)≤_
  apply (measureReal_union_le _ _).trans
  apply add_le_add_left
  have cost := original_atom_relative_tail n n 2 nz (ν n) (μ n) ep (qp.trans_le q)
  apply cost.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
  apply Real.exp_le_exp.mpr
  have pr := mul_le_mul_of_nonneg_left q (mul_nonneg vp.le (Nat.cast_nonneg (α:=ℝ) n))
  change -v*((n:ℝ)*(ν n).real {2})≤-(v*qmin*(n:ℝ))
  linarith only [pr]

end GTAll.Quenched
