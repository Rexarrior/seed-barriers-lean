import GTAll.OriginalDegreeList
import GTAll.FixedMarginTyped
import GTAll.IIDMarginBands
import GTAll.DegreeExpansion

namespace GTAll.ClockMargins
open Filter Finset MeasureTheory GTAll.TypedMargin GTAll.Clocks GTAll.Prescribed GTAll.GraphPorts GTAll.ERCenter
open scoped Topology
set_option autoImplicit false

/-- The prescribed iid theorem with exact variance correction and factorial
    third moment at the manuscript seed center. Independent threshold arrays
    here are products of the same unbounded positive-integer law. -/
theorem prescribed_fixed_margins (c q γ β C ξ : ℝ) (c0 : 0<c) (xp : 0<ξ)
    (gp : 0<γ) (g1 : γ≤1) (bp : 0<β) (b1 : β<1) (bq : β<q)
    (d : ℕ → ℝ) (growth : Tendsto d atTop atTop)
    (sparse : Tendsto (fun n : ℕ => d n^7/(n:ℝ)) atTop (𝓝 0)) :
    ∃ B C₀ c₀ : ℝ,0<B ∧ 0<C₀ ∧ 0<c₀ ∧ ∀ᶠ n : ℕ in atTop,∀ [Nonempty (Fin n)] (k : ℕ) [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (deg : Fin n → ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i)))
    [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
    [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))],
    mean (fun i => (deg i:ℝ))=d n → (∀ i,|(deg i:ℝ)-d n|≤C*Real.sqrt (d n)) →
    ν.real {0}=0 → ν.real {1}=(1-c/d n)/d n → q≤ν.real {2} →
    let v := mean (fun i => ((deg i:ℝ)-d n)^2)/d n
    let b := (c+1-v)/d n+c*(v-1)/d n^2
    let K := (ν.real {2}-ν.real {1})*(mean (fun i => ((deg i).descFactorial 3:ℝ))/d n)
    ξ≤c+1-v → FixedConclusions (fun _ => ν) idx (d n) γ β (b^2/(2*K)) B C₀ c₀ := by
  have qp := bp.trans bq
  let b₁ := (|c|+1+C^2)+|c| *(C^2+1)
  have bpos : 0<b₁ := by dsimp [b₁]; positivity
  obtain ⟨B,C₀,c₀,bp',cp,cc,typed⟩ := typed_fixed_margins q γ β C 1 (ξ/2) b₁ (q/32) 4 gp g1 bp b1 bq
    (by positivity) bpos (by positivity) (by norm_num) d growth sparse
  refine ⟨B,C₀,c₀,bp',cp,cc,?_⟩
  filter_upwards [typed,growth.eventually (iid_bands c C q ξ c0 qp xp),growth.eventually (eventually_ge_atTop (1:ℝ))] with n thm ext d1
  intro _ k _ _ _ deg ν _ idx _ _ _ _ avg env zero one two
  dsimp only
  intro hv
  have hn : 0<n := Fintype.card_fin n ▸ Fintype.card_pos
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have dp : 0<d n := by linarith
  obtain ⟨hid,hik,bands⟩ := ext n hn deg ν avg env zero one two hv
  have atom : ν.real {1}≤1/d n := by rw [one]; exact div_le_div_of_nonneg_right (sub_le_self _ (div_nonneg c0.le dp.le)) dp.le
  have twoMean : q≤mean (fun _ : Fin n => ν.real {2}) := by
    unfold mean; simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    convert two using 1; field_simp
  have ans := (thm k deg (fun _ => ν) idx avg env (fun _ => zero) (fun _ => atom) twoMean bands).1
  rwa [hid,hik] at ans
end GTAll.ClockMargins
