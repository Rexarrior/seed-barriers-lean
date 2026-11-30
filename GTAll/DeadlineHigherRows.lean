import GTAll.DeadlineMarkRows

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Revealment

/-- For thresholds at least three, the maximum over all admissible
ranks costs just one Bernstein tail, using the deterministic endpoint.
The same upper bound therefore applies to a data-dependent rank. -/
theorem deadline_higher_rows {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (L seed : Finset V) (q : V → ℕ) (R : ℕ)
    (three : ∀ v∈L \ seed,3≤q v) (room : R≤n) {p t : ℝ} (hp : 0<p) (h1 : p<1) (tp : 0<t)
    (budget : ((L \ seed).card:ℝ)*(R.choose 3:ℝ)*p^3≤t/2) :
    let ν := cube (fun _ : Fin n => p) (fun _ => ⟨hp,h1⟩)
    let P := Measure.pi (fun _ : V => ν)
    P.real {x | ∃ r≤R,t≤((bornOutside L seed q n x r).card:ℝ)}≤2*Real.exp (-(3*t/16)) := by
  let ν := cube (fun _ : Fin n => p) (fun _ => ⟨hp,h1⟩)
  let P := Measure.pi (fun _ : V => ν)
  let F (x : V → Bits (Fin n)) (r) := ((bornOutside L seed q n x r).card:ℝ)
  let V₀ := ((L \ seed).card:ℝ)*(R.choose 3:ℝ)*p^3
  have result := (deadline_mark_rows L seed q 3 R three room hp h1 (half_pos tp)).1 R le_rfl
  have mean : (∫ x,F x R ∂P)≤t/2 := result.1.trans budget
  have sub : {x | ∃ r≤R,t≤F x r}⊆{x | t/2≤|F x R-∫ y,F y R ∂P|} := by
    intro x hx
    obtain ⟨r,early,cross⟩ := hx
    have mono : F x r≤F x R := by dsimp only [F]; exact_mod_cast card_le_card (bornOutside_mono L seed q n x early)
    exact (show t/2≤F x R-(∫ y,F y R ∂P) by linarith only [mean,mono,cross]).trans (le_abs_self _)
  have vpos : 0≤V₀ := by dsimp [V₀]; positivity
  have den : 0<2*(V₀+t/2/3) := by positivity
  have ratio : 3*t/16≤(t/2)^2/(2*(V₀+t/2/3)) := by
    apply (le_div_iff₀ den).mpr
    calc
      _ ≤ 3*t/16*(2*(t/2+t/2/3)) := by gcongr
      _ = _ := by ring
  apply (measureReal_mono (μ:=P) sub).trans (result.2.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  simpa only [neg_div] using neg_le_neg ratio

end GTAll.Quenched
