import GTAll.QuenchedNumericalCompletedRows
import GTAll.DeadlinePhysicalPrefix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
namespace GTAll.Service
open Finset Filter MeasureTheory Topology GTAll.Revealment
open Classical
variable {V C Ω : Type*} [Fintype V] [LinearOrder V] [DecidableEq C] [MeasurableSpace Ω]

/-- Every fixed finite physical word is eventually unchanged by truncation
at integer times tending to infinity. No positivity of vertex times is needed. -/
theorem unrestricted_rows_eventually_exact (M : Model V C) (nd : M.deadline=none) (b : Edges V)
    (pad : ℕ → V → Bool) (f : ℕ) (s : State V C) :
    ∀ᶠ m : ℕ in atTop,physicalUColumns (through M m) b pad f s=physicalUColumns M b pad f s := by
  induction f generalizing s with
  | zero => exact .of_forall fun _ => rfl
  | succ f ih =>
    have head (m : ℕ) := congrArg List.head? (physical_deadline_takeWhile M nd ∅ ∅ b 1 s m)
    cases h : next M ∅ ∅ b s with
    | none =>
      apply Eventually.of_forall
      intro m
      have no : next (through M m) ∅ ∅ b s=none := by
        have same := head m
        cases k : next (through M m) ∅ ∅ b s <;> simp [bundles,h,k] at same ⊢
      simp [physicalUColumns,h,no]
    | some q =>
      obtain ⟨k,high⟩ := exists_nat_gt q.source.time
      filter_upwards [eventually_ge_atTop k,ih (appendBundle M s q)] with m km tail
      have before : q.source.time≤(m:ℝ) := high.le.trans (by exact_mod_cast km)
      have yes : next (through M m) ∅ ∅ b s=some q := by
        have same := head m
        cases k : next (through M m) ∅ ∅ b s <;> simp [bundles,h,k,before] at same ⊢
        exact same
      simp only [physicalUColumns,h,yes]
      exact congrArg (List.cons (physicalUColumn M b pad s q)) tail

/-- Any real observation of the unrestricted component columns is measurable
in the full numerical delay vector, also on a continuous clock space. -/
theorem unrestricted_completed_column_measurable [Fintype C] (M : Model V C) (nd : M.deadline=none)
    (d : V → Ω → ℝ) (md : ∀ v,Measurable (d v)) (order : List (C×V)) (b : Edges V)
    (f : ℕ) (fill : PhysicalCell V f (Fintype.card V) → Bool)
    (F : (∀ c,Bits (Fin f × Fin (members M c).card)) → ℝ) :
    Measurable (fun ω => F (wordColumns M (physicalWord (withDelay M (fun v => d v ω)) b f (Fintype.card V)
      (initial order ∅) fill))) := by
  let A ω := withDelay M (fun v => d v ω)
  let T (m : ℕ) (ω : Ω) := F (wordColumns M (physicalWord (through (A ω) m) b f (Fintype.card V) (initial order ∅) fill))
  apply measurable_of_tendsto_metrizable (f:=T) (fun m => numerical_completed_column_observation M d md order b m f fill F)
  apply tendsto_pi_nhds.mpr
  intro ω
  apply tendsto_const_nhds.congr'
  filter_upwards [unrestricted_rows_eventually_exact (A ω) nd b (uPrivate fill) f (initial order ∅)] with m same
  exact congrArg (fun rows => F (physicalUTape M f rows (fun i => uPrivate fill i.val))) same.symm
end GTAll.Service
