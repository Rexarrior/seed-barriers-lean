import GTAll.Closure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GTAll.SeedTrials
open Finset MeasureTheory Filter
open scoped Topology
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Take ι to be the subtype of a-element subsets of the vertex set.
    For a fixed environment the independent seed trial is uniform on ι. -/
noncomputable def prob (A : Finset ι) : ℝ := (A.card:ℝ) / Fintype.card ι

theorem between (A : Finset ι) : 0 ≤ prob A ∧ prob A ≤ 1 := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le,
    (div_le_one hn).mpr (by exact_mod_cast card_le_univ A)⟩

omit [Nonempty ι] in
/-- Square of the conditional probability is the conditional probability of
    two independent successes on the same environment. -/

theorem two_trials (A : Finset ι) : prob (A ×ˢ A) = (prob A)^2 := by
  simp [prob, Finset.card_product, Fintype.card_prod, div_pow, pow_two, div_mul_div_comm]

theorem event_gap [DecidableEq ι] (A B : Finset ι) :
    (prob A-prob B)^2 ≤ prob ((A \ B) ∪ (B \ A)) := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hdis : Disjoint (A \ B) (B \ A) := by
    exact Finset.disjoint_left.mpr (fun _ h k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1)
  have hA := card_sdiff_add_card_inter A B
  have hB := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hB
  have hrA : ((A \ B).card:ℝ)+(A ∩ B).card = A.card := by exact_mod_cast hA
  have hrB : ((B \ A).card:ℝ)+(A ∩ B).card = B.card := by exact_mod_cast hB
  have h : |(A.card:ℝ) - B.card| ≤ ((A \ B).card:ℝ)+(B \ A).card := by
    apply abs_le.mpr
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (A \ B).card, Nat.cast_nonneg (α := ℝ) (B \ A).card]
  have h' : |prob A-prob B| ≤ prob ((A \ B) ∪ (B \ A)) := by
    unfold prob
    rw [← sub_div, abs_div, abs_of_pos hn, card_union_of_disjoint hdis, Nat.cast_add]
    exact div_le_div_of_nonneg_right h hn.le
  have b := h'.trans (between _).2
  calc
    _ = |prob A-prob B| * |prob A-prob B| := by rw [← sq_abs, pow_two]
    _ ≤ |prob A-prob B| * 1 := mul_le_mul_of_nonneg_left b (abs_nonneg _)
    _ ≤ _ := by simpa using h'

/-- Integrate the pointwise bound over any environment law, including
    unbounded discrete threshold labels. -/
theorem annealed_gap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [DecidableEq ι] (A B : Ω → Finset ι)
    (hD : Measurable fun ω => prob ((A ω \ B ω) ∪ (B ω \ A ω))) :
    (∫ ω, (prob (A ω)-prob (B ω))^2 ∂μ) ≤ ∫ ω, prob ((A ω \ B ω) ∪ (B ω \ A ω)) ∂μ := by
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) _
    (Filter.Eventually.of_forall (fun ω => event_gap (A ω) (B ω)))
  exact (integrable_const (1:ℝ)).mono' hD.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (between _).1]
      exact (between _).2))

/-- The last limit passage in the two-copy argument. μ₁ and μ₂ here are the
    two sequences of moments, and are not identified with graph observables
    by this algebraic consequence. -/
theorem second_moment_limit (m₁ m₂ : ℕ → ℝ) (q : ℝ)
    (h₁ : Tendsto m₁ atTop (𝓝 q)) (h₂ : Tendsto m₂ atTop (𝓝 (q^2))) :
    Tendsto (fun n => m₂ n - 2*q*m₁ n + q^2) atTop (𝓝 0) := by
  convert (h₂.sub (tendsto_const_nhds.mul h₁)).add (tendsto_const_nhds (x := q^2)) using 2
  ring

end GTAll.SeedTrials
