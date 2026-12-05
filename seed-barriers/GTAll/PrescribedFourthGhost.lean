import GTAll.PathGhost
namespace GTAll.Path
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem lp_running_four (Y : Ω → ℕ → ℝ) (hm : ∀ t,MemLp (fun x => Y x t) 4 μ) (n : ℕ) :
    MemLp (fun x => running (Y x) n) 4 μ := by
  induction n with
  | zero => exact (hm _).abs
  | succ n ih => exact ih.sup (hm _).abs


theorem integral_fourth {f : Ω → ℝ} (h : MemLp f 4 μ) : Integrable (fun x => (f x)^4) μ := by
  have h' : MemLp f (4:ℕ) μ := h
  simpa only [Real.norm_eq_abs,(show Even 4 from ⟨2,rfl⟩).pow_abs] using h'.integrable_norm_pow (by decide)

variable [IsProbabilityMeasure μ]

theorem fourth_integral_jensen (f : Ω → ℝ) (h : MemLp f 4 μ) :
    (∫ x,f x ∂μ)^4 ≤ ∫ x,(f x)^4 ∂μ := by
  have h₂ : MemLp f 2 μ := h.mono_exponent (by norm_num)
  have hsq : MemLp (fun x => (f x)^2) 2 μ := by
    apply (memLp_two_iff_integrable_sq (h.1.pow 2)).mpr
    change Integrable (fun x => ((f x)^2)^2) μ
    simpa only [←pow_mul] using integral_fourth h
  have a := pow_le_pow_left₀ (sq_nonneg _) (square_integral f h₂) 2
  have b := square_integral _ hsq
  simpa only [←pow_mul] using a.trans b

/-- On an arbitrary finite observation grid, center the fourth moment
using a second independent sample with unit constant. -/
theorem ghost_jensen_fourth (Y : Ω → ℕ → ℝ) (hy : ∀ t,MemLp (fun x => Y x t) 4 μ) (n : ℕ) :
    (∫ x,(running (fun t => Y x t-∫ y,Y y t ∂μ) n)^4 ∂μ) ≤
    ∫ a : Ω × Ω,(running (fun t => Y a.1 t-Y a.2 t) n)^4 ∂μ.prod μ := by
  have first : MeasurePreserving (Prod.fst : Ω × Ω → Ω) (μ.prod μ) μ := ⟨measurable_fst,by simp⟩
  have second : MeasurePreserving (Prod.snd : Ω × Ω → Ω) (μ.prod μ) μ := ⟨measurable_snd,by simp⟩
  let H (x y : Ω) (t : ℕ) := Y x t-Y y t
  have joint : Integrable (fun a : Ω × Ω => (running (H a.1 a.2) n)^4) (μ.prod μ) :=
    (lp_running_four _ (fun t => ((hy t).comp_measurePreserving first).sub
      ((hy t).comp_measurePreserving second)) n) |> integral_fourth
  have sec (x : Ω) (t : ℕ) : MemLp (fun y => H x y t) 4 μ := (memLp_const _).sub (hy t)
  have sect (x : Ω) : Integrable (fun y => (running (H x y) n)^4) μ :=
    (lp_running_four _ (sec x) n) |> integral_fourth
  rw [integral_prod _ joint]
  apply integral_mono ((lp_running_four _ (fun t => (hy t).sub (memLp_const _)) n) |> integral_fourth)
    joint.integral_prod_left
  intro x
  obtain ⟨t,ht,eq⟩ := running_attained (fun t => Y x t-∫ y,Y y t ∂μ) n
  have center : (∫ y,H x y t ∂μ)=Y x t-∫ y,Y y t ∂μ := by
    dsimp only [H]
    rw [integral_sub (integrable_const _) ((hy t).integrable (by norm_num))]
    simp
  change (running (fun k => Y x k-∫ y,Y y k ∂μ) n)^4 ≤ ∫ y,(running (H x y) n)^4 ∂μ
  rw [eq,(show Even 4 from ⟨2,rfl⟩).pow_abs,← center]
  apply (fourth_integral_jensen _ (sec x t)).trans
  apply integral_mono (integral_fourth (sec x t)) (sect x)
  intro y
  change (H x y t)^4 ≤ (running (H x y) n)^4
  rw [← (show Even 4 from ⟨2,rfl⟩).pow_abs (H x y t)]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_running _ ht) 4

end GTAll.Path
