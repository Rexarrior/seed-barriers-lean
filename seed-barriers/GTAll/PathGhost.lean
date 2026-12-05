import GTAll.PathCopies
import Mathlib.MeasureTheory.Function.LpOrder

namespace GTAll.Path

open MeasureTheory
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem measurable_running (Y : Ω → ℕ → ℝ) (hm : ∀ t,Measurable (fun x => Y x t)) (n : ℕ) :
    Measurable (fun x => running (Y x) n) := by
  induction n with
  | zero => exact (hm _).norm
  | succ n ih => exact ih.max (hm _).norm

theorem lp_running (Y : Ω → ℕ → ℝ) (hm : ∀ t,MemLp (fun x => Y x t) 2 μ) (n : ℕ) :
    MemLp (fun x => running (Y x) n) 2 μ := by
  induction n with
  | zero => exact (hm _).abs
  | succ n ih => exact ih.sup (hm _).abs

variable [IsProbabilityMeasure μ]

theorem ghost_jensen (Y : Ω → ℕ → ℝ) (hy : ∀ t,MemLp (fun x => Y x t) 2 μ) (n : ℕ) :
    (∫ x,(running (fun t => Y x t-∫ y,Y y t ∂μ) n)^2 ∂μ) ≤
    ∫ a : Ω × Ω,(running (fun t => Y a.1 t-Y a.2 t) n)^2 ∂μ.prod μ := by
  have first : MeasurePreserving (Prod.fst : Ω × Ω → Ω) (μ.prod μ) μ := ⟨measurable_fst,by simp⟩
  have second : MeasurePreserving (Prod.snd : Ω × Ω → Ω) (μ.prod μ) μ := ⟨measurable_snd,by simp⟩
  let H (x y : Ω) (t : ℕ) := Y x t-Y y t
  have joint : Integrable (fun a : Ω × Ω => (running (H a.1 a.2) n)^2) (μ.prod μ) :=
    (lp_running _ (fun t => ((hy t).comp_measurePreserving first).sub
      ((hy t).comp_measurePreserving second)) n).integrable_sq
  have sec (x : Ω) (t : ℕ) : MemLp (fun y => H x y t) 2 μ := (memLp_const _).sub (hy t)
  have sect (x : Ω) : Integrable (fun y => (running (H x y) n)^2) μ :=
    (lp_running _ (sec x) n).integrable_sq
  rw [integral_prod _ joint]
  apply integral_mono ((lp_running _ (fun t => (hy t).sub (memLp_const _)) n).integrable_sq)
    joint.integral_prod_left
  intro x
  obtain ⟨t,ht,eq⟩ := running_attained (fun t => Y x t-∫ y,Y y t ∂μ) n
  have center : (∫ y,H x y t ∂μ)=Y x t-∫ y,Y y t ∂μ := by
    dsimp only [H]
    rw [integral_sub (integrable_const _) ((hy t).integrable one_le_two)]
    simp
  change (running (fun k => Y x k-∫ y,Y y k ∂μ) n)^2 ≤ ∫ y,(running (H x y) n)^2 ∂μ
  rw [eq,sq_abs,← center]
  apply (square_integral _ (sec x t)).trans
  apply integral_mono (sec x t).integrable_sq (sect x)
  intro y
  change (H x y t)^2 ≤ (running (H x y) n)^2
  rw [← sq_abs (H x y t)]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_running _ ht) 2

end GTAll.Path
