import GTAll.AnnealedManuscriptVariance
import GTAll.AnnealedPhysicalRankLimit

namespace GTAll.ERCenter
open MeasureTheory Filter Topology GTAll.Rows GTAll.Quenched GTAll.Marks

/-- Characteristic limit of the completed original marked queue at the
manuscript's first maximizing rank and literal shifted seed budget.
A varying threshold distribution and every fixed real argument are allowed. -/
theorem manuscript_center_transform {d : ℕ → ℝ} (c q₀ L x : ℝ) (cp : 0<c) (qp : 0<q₀)
    (large : 1+16*c/q₀<L) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n, IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q₀≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) (S : ∀ n,Finset (Fin n)) :
    let q n := (ν n).real {2}
    let g n := thresholdCDF (ν n)
    let r (n : ℕ) := firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n))
    let C (n : ℕ) := height n (d n/n) (g n) (r n)
    let Q (n : ℕ) := bin (d n/n) (r n) (g n)
    let w (n : ℕ) := Real.sqrt (n/(q n*d n^3))
    (∀ᶠ n in atTop,(S n).card=⌊C n+x*w n⌋₊) →
    ∀ ξ : ℝ,Tendsto (fun n =>
      let m := Fintype.card {v : Fin n // v∉S n}
      let P := (Measure.pi (fun _ : Fin n => ν n)).prod (innovationLaw n (Fin n) (μ n))
      let X (z : (Fin n → ℕ) × Innovations n (Fin n)) := lastingCount (S n) z.1 (fullTape (S n) z.1 z.2) (r n)
      ∫ z,Complex.exp ((((X z:ℝ)-m*Q n)*(ξ/w n):ℝ)*Complex.I) ∂P) atTop
        (𝓝 (Complex.exp (-((c*ξ^2:ℝ):ℂ)/2))) := by
  intro q g r C Q w card ξ
  have var := manuscript_center_variance c q₀ L x cp qp large pos lower upper ν atoms
  have inv : Tendsto (fun n => (w n)⁻¹) atTop (𝓝 0) := by
    apply width_inverse_limit _ (component_window_rates pos lower upper).2.2
    filter_upwards [pos] with n h
    exact ⟨h.le,measureReal_nonneg,measureReal_le_one⟩
  have small : Tendsto (fun n => ξ/w n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_const_nhds (x:=ξ)).mul inv
  have eq (n) (h : (μ n).real {true}=d n/n) : bin ((μ n).real {true}) (r n) (thresholdCDF (ν n))=Q n := by
    rw [h]
  apply (physical_rank_characteristic_limit r S ν μ _ small ?_).congr'
  · filter_upwards [edge] with n h
    dsimp only
    rw [eq n h]
  · refine (var.mul_const (ξ^2)).congr' ?_
    filter_upwards [edge,card] with n h sc
    have m : Fintype.card {v : Fin n // v∉S n}=n-(S n).card := by simp [Fintype.card_subtype_compl]
    have le : (S n).card≤n := by simpa using (S n).card_le_univ
    dsimp only
    rw [eq n h,m,Nat.cast_sub le,sc]
    change _/w n^2*ξ^2=_*(ξ/w n)^2
    ring

end GTAll.ERCenter
