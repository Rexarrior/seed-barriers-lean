import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Dirac

namespace GTAll.Marks
open MeasureTheory Finset
variable {I J : Type*}

/-- A batch reads at a given time can depend on all earlier answers. -/
def Causal (rank : I → ℕ) (address : (I → Bool) → I → J) : Prop :=
  ∀ x y i, (∀ j, rank j < rank i → x j = y j) → address x i = address y i

def replay (rank : I → ℕ) (address : (I → Bool) → I → J) (ω : J → Bool) :
    ℕ → I → Bool
  | 0, _ => false
  | t+1, i => if rank i = t then ω (address (replay rank address ω t) i)
    else replay rank address ω t i

theorem replay_past (rank : I → ℕ) (address : (I → Bool) → I → J) (ω : J → Bool)
    {t u : ℕ} (htu : t ≤ u) (i : I) (hi : rank i < t) :
    replay rank address ω u i = replay rank address ω t i := by
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ u hu ih => simpa [replay, show rank i ≠ u by omega] using ih

theorem replay_fiber (rank : I → ℕ) (address : (I → Bool) → I → J)
    (causal : Causal rank address) (ω : J → Bool) (T : ℕ) (hT : ∀ i, rank i < T)
    (x : I → Bool) : replay rank address ω T = x ↔ ∀ i, ω (address x i) = x i := by
  constructor
  · rintro rfl i
    have eqA := causal (replay rank address ω T) (replay rank address ω (rank i)) i
      (fun j hj => replay_past _ _ _ (hT i).le j hj)
    rw [eqA, replay_past _ _ _ (hT i) i (by omega : rank i < rank i+1)]
    simp [replay]
  · intro hx
    have agree (t : ℕ) : ∀ i, rank i < t → replay rank address ω t i = x i := by
      induction t with
      | zero => intro i hi; omega
      | succ t ih =>
        intro i hi
        by_cases hr : rank i = t
        · rw [replay, if_pos hr, causal _ x i (fun j hj => ih j (hr ▸ hj)), hx]
        · rw [replay, if_neg hr]
          exact ih i (by omega)
    exact funext (fun i => agree T i (hT i))

/-- Actual equality of probability measures for the whole output array. A
    possible address reused on a different branch causes no problem; only
    injectivity along each fixed answer array is required. -/
theorem replay_product [Fintype I] [Fintype J] (μ : Measure Bool) [IsProbabilityMeasure μ]
    (rank : I → ℕ) (address : (I → Bool) → I → J) (causal : Causal rank address)
    (fresh : ∀ x, Function.Injective (address x)) (T : ℕ) (hT : ∀ i, rank i < T) :
    (Measure.pi (fun _ : J => μ)).map (fun ω => replay rank address ω T) =
      Measure.pi (fun _ : I => μ) := by
  classical
  apply Measure.ext_of_singleton
  intro x
  let A : J → Set Bool := fun j => {b | ∀ i, address x i = j → b = x i}
  have him (i : I) : A (address x i) = {x i} := by
    ext b
    constructor
    · exact fun h => h i rfl
    · intro h k hk
      simpa [(fresh x hk)] using h
  have hout (j : J) (h : j ∉ univ.image (address x)) : A j = Set.univ := by
    ext b
    simp only [Set.mem_univ, iff_true]
    intro i hi
    exact (h (mem_image.mpr ⟨i,mem_univ _,hi⟩)).elim
  have fiber : (fun ω => replay rank address ω T) ⁻¹' {x} = Set.pi Set.univ A := by
    ext ω
    change replay rank address ω T = x ↔ _
    rw [replay_fiber rank address causal ω T hT x]
    exact ⟨fun h _ _ i he => he ▸ h i, fun h i => h (address x i) (Set.mem_univ (address x i)) i rfl⟩
  rw [Measure.map_apply (Measurable.of_discrete) (measurableSet_singleton _), fiber,
    ← Set.univ_pi_singleton x, Measure.pi_pi, Measure.pi_pi]
  rw [← Finset.prod_subset (s₁ := univ.image (address x)) (s₂ := univ)
    (subset_univ _) (by intro j _ hj; rw [hout j hj, measure_univ]), prod_image (fresh x).injOn]
  exact prod_congr rfl (fun i _ => congrArg μ (him i))

end GTAll.Marks
