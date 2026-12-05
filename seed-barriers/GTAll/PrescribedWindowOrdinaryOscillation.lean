import GTAll.PrescribedWindowCenteredOrdinary

namespace GTAll.Clocks
open MeasureTheory Finset Filter GTAll.Path GTAll.ClockMargins

private theorem field_abs_bound {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n)) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (u : ℝ) (w : ∀ i,(Fin (j i) → ℝ) × ℕ) :
    |ordinaryField j S ν u w|≤∑ i,(j i:ℝ) := by
  unfold ordinaryField
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  by_cases yes : i∈S
  · simp [yes]
  · simp only [if_neg yes]
    obtain ⟨a,b⟩ := (ordinary_mean_bounds (j i) ν u).2
    unfold ordinaryLoss
    split <;> apply abs_le.mpr <;> constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (j i)]

/-- Uniform two-sided oscillation about any deterministic interior clock time,
on the actual continuum and the original threshold/clock law. No conditioning
on survival or on an independent copy of the field is used. -/
theorem physical_ordinary_oscillation {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n)) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {d l r u₀ e : ℝ}
    (cap : ∀ i,(j i:ℝ)≤2*d) (thin : ν.real {1}*d≤1) (ln : 0≤l) (mid : u₀∈Set.Icc l r) (ep : 0<e) :
    let P := Measure.pi (fun i => clockRowLaw (j i) ν)
    P.real {ω | ∃ u∈Set.Icc l r,e≤|ordinaryField j S ν u ω-ordinaryField j S ν u₀ ω|} ≤
      512*n*d^2*(r-l)/e^2 := by
  classical
  intro P
  let X (i : Fin n) (ω : ∀ v,(Fin (j v) → ℝ) × ℕ) (s : Time l r) := if i∈S then 0 else
    ordinaryLoss (j i) s.val (ω i)-ordinaryLoss (j i) l (ω i)
  let M ω := ⨆ s : Time l r,|centered X P ω s|
  have approx (ω : ∀ v,(Fin (j v) → ℝ) × ℕ) (u : Time l r) :
      |ordinaryField j S ν u.val ω-ordinaryField j S ν l ω|≤M ω := by
    have bounded : BddAbove (Set.range (fun s => |centered X P ω s|)) := by
      refine ⟨2*∑ i,(j i:ℝ),?_⟩
      rintro _ ⟨s,rfl⟩
      change |centered X P ω s|≤_
      rw [show centered X P ω s=_ from ordinary_field_increment j S ν s ω]
      have tri := abs_sub (ordinaryField j S ν s.val ω) (ordinaryField j S ν l ω)
      linarith only [tri,field_abs_bound j S ν s.val ω,field_abs_bound j S ν l ω]
    have lower := le_ciSup bounded u
    simpa only [show centered X P ω u=_ from ordinary_field_increment j S ν u ω] using lower
  have original := ordinary_clock_loss_supremum j S ν cap thin ln (mid.1.trans mid.2)
  let E := {ω | (e/2)^2 ≤ (M ω)^2}
  have pay := mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=fun ω => (M ω)^2)
    (.of_forall fun ω => sq_nonneg _) original.2.1 ((e/2)^2)
  change (e/2)^2*P.real E≤_ at pay
  have sub : {ω | ∃ u∈Set.Icc l r,e≤|ordinaryField j S ν u ω-ordinaryField j S ν u₀ ω|}⊆E := by
    rintro ω ⟨u,hu,h⟩
    have tri := abs_sub_le (ordinaryField j S ν u ω) (ordinaryField j S ν l ω) (ordinaryField j S ν u₀ ω)
    rw [abs_sub_comm (ordinaryField j S ν l ω) (ordinaryField j S ν u₀ ω)] at tri
    have half : e/2≤M ω := by linarith only [h,tri,approx ω ⟨u,hu⟩,approx ω ⟨u₀,mid⟩]
    exact pow_le_pow_left₀ (half_pos ep).le half 2
  apply (measureReal_mono (μ:=P) sub).trans
  apply (le_div_iff₀ (sq_pos_of_pos ep)).mpr
  have absCost := pay.trans original.2.2
  linarith only [absCost]

/-- Exact Lipschitz bound for the clock change of variables on [0,1/2]. -/
theorem early_clock_increment {a b : ℝ} (ab : a≤b) (bh : b≤1/2) :
    clockTime b-clockTime a≤2*(b-a) := by
  have ap : 0<1-a := by linarith
  have bp : 0<1-b := by linarith
  unfold GTAll.ClockMargins.clockTime
  rw [show -Real.log (1-b)- -Real.log (1-a)=Real.log (1-a)-Real.log (1-b) by ring,
    ←Real.log_div ap.ne' bp.ne']
  have rat := Real.log_le_sub_one_of_pos (div_pos ap bp)
  apply rat.trans
  apply (sub_le_iff_le_add).mpr
  apply (div_le_iff₀ bp).mpr
  have non := mul_nonneg (sub_nonneg.mpr ab) (show 0≤1-2*b by linarith)
  nlinarith only [non]

end GTAll.Clocks
