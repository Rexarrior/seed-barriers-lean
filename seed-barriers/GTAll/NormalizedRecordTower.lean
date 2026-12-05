import GTAll.WeightedRecordTower
import GTAll.RestrictedFourier

namespace GTAll.Energy
open Finset GTAll.Revealment
open Classical

/-- A padded increment is zero throughout each unused pre-service fiber.
    Multiplying its conditional second moment by the predictable use
    indicator therefore preserves it pointwise. -/
theorem weighted_fiber_padding {α τ : Type*} [Fintype α] [DecidableEq τ]
    (tag : α → τ) (w f : α → ℝ) (used : τ → Bool)
    (pad : ∀ x,used (tag x)=false → f x=0) (t : τ) :
    (if used t then weightedFiber tag w f t else 0) = weightedFiber tag w f t := by
  cases h : used t with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    symm
    unfold weightedFiber
    have vanish : ∑ x∈univ.filter (fun x => tag x=t),w x*f x=0 := by
      apply sum_eq_zero; intro x hx
      have off : used (tag x)=false := (mem_filter.mp hx).2 ▸ h
      rw [pad x off,mul_zero]
    dsimp only
    rw [vanish,zero_div]

/-- The outer quotient conditions on a lower-record event. Each inner
    weighted fiber conditions on the later pre-service information.
    This form permits groups of lower records and in particular every
    attained lower-record atom. -/
theorem normalize_record_isometry {ι τ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq τ]
    {p C : ℝ} (hp : 0<p) (h1 : p<1) (k : ℕ)
    (tag : Fin k → Bits ι → τ) (D : Fin k → Bits ι → ℝ)
    (N J : Bits ι → ℝ) (gate used : τ → Bool) (keep : Bits ι → Bool)
    (visible : ∀ j x,gate (tag j x)=keep x)
    (pad : ∀ j x,used (tag j x)=false → D j x=0) :
    let E (f : Bits ι → ℝ) := GTAll.Revealment.expect (fun _ => p) (fun x => if keep x then f x else 0)
    let E₀ (f : Bits ι → ℝ) := E f / E (fun _ => 1)
    let pre (j : Fin k) t := weightedFiber (tag j) (mass (fun _ => p)) (fun x => (D j x)^2) t
    (E (fun x => (N x)^2)=(∑ j,E (fun x => (D j x)^2))) →
    E (fun x => (N x)^2) ≤ C*E J →
    E₀ (fun x => (N x)^2)=E₀ (fun x => ∑ j,if used (tag j x) then pre j (tag j x) else 0) ∧
      E₀ (fun x => (N x)^2) ≤ C*E₀ J := by
  let E (f : Bits ι → ℝ) := GTAll.Revealment.expect (fun _ => p) (fun x => if keep x then f x else 0)
  let pre (j : Fin k) t := weightedFiber (tag j) (mass (fun _ => p)) (fun x => (D j x)^2) t
  let val (j : Fin k) (x : Bits ι) := if used (tag j x) then pre j (tag j x) else 0
  dsimp only
  intro iso bound
  have eq (j : Fin k) (x : Bits ι) : val j x = pre j (tag j x) := by
    apply weighted_fiber_padding
    intro y h; rw [pad j y h,zero_pow (by decide : 2≠0)]
  have one (j : Fin k) : E (val j)=E (fun x => (D j x)^2) := by
    simpa only [E,eq,pre,visible] using cube_gated_tower hp h1 (tag j) (fun x => (D j x)^2) gate
  have sumEq : E (fun x => ∑ j,val j x)=∑ j,E (val j) := by
    have pull (x : Bits ι) : (if keep x then ∑ j,val j x else 0)=∑ j,if keep x then val j x else 0 := by
      cases h : keep x <;> simp [h]
    simp only [E,pull,GTAll.Service.finite_expect_sum]
  have nn : 0≤E (fun _ => 1) := by
    apply sum_nonneg; intro x _
    apply mul_nonneg (mass_nonnegative _ (fun _ => ⟨hp,h1⟩) x)
    cases h : keep x <;> simp [h]
  constructor
  · apply congrArg (fun z : ℝ => z/E (fun _ => 1))
    exact iso.trans ((sum_congr rfl (fun j _ => (one j).symm)).trans sumEq.symm)
  · simpa only [mul_div_assoc] using div_le_div_of_nonneg_right bound nn

end GTAll.Energy
