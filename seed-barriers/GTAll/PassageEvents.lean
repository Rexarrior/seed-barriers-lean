import GTAll.MiddleMargin
import GTAll.ERTerminal

namespace GTAll.ERFixedMargin
open Finset MeasureTheory GTAll.Marks GTAll.HitTimes GTAll.Endpoints

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
set_option autoImplicit false

noncomputable def meanLine (S : Finset V) (ν : Measure ℕ) (μ : Measure Bool) (t : ℕ) :=
  S.card+(Fintype.card V-S.card:ℝ)*erParameter ν μ t-t

theorem count_split (S : Finset V) (ν : Measure ℕ) (μ : Measure Bool) (t : ℕ)
    (w : (V → ℕ) × Innovations n V) :
    (S.card:ℝ)+lastingCount S w.1 (fullTape S w.1 w.2) t-t=
    meanLine S ν μ t+centeredCount S ν μ t w := by
  have m : Fintype.card {v // v∉S}=Fintype.card V-S.card := by simp [Fintype.card_subtype_compl]
  unfold centeredCount meanLine
  rw [m,Nat.cast_sub (card_le_univ S)]; ring

theorem lower_physical_test (hn : Fintype.card V≤n) (S : Finset V) (t : ℕ)
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {e : ℝ} (ep : 0<e) (negative : meanLine S ν μ t≤ -e) :
    let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
    P.real {w | t<(closure (graph w.2.1) w.1 S).card}≤16*Fintype.card V*erParameter ν μ t/e^2 := by
  let A := {w : (V → ℕ) × Innovations n V | ∃ j≤t,e< |centeredCount S ν μ j w|}
  apply (measureReal_mono (s₂:=A) ?_).trans (er_empirical_maximal S ν μ t ep).1
  intro w late
  have live := (full_extinction hn S w.1 w.2).2 t late
  have positive : (0:ℝ)<(S.card:ℝ)+lastingCount S w.1 (fullTape S w.1 w.2) t-t := by exact_mod_cast live
  rw [count_split] at positive
  exact ⟨t,le_rfl,(by linarith : e<centeredCount S ν μ t w).trans_le (le_abs_self _)⟩

end GTAll.ERFixedMargin
