import GTAll.MarkTheorem
import Mathlib.MeasureTheory.Measure.Real

namespace GTAll.ERCenter
open MeasureTheory GTAll.Marks

/-- The sign of the minimum on the integer early interval is exactly the
physical first-passage test. In particular, latent post-stop coordinates
cannot create a false positive even if the queue later increases again. -/
theorem positive_early_iff_original_size {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hn : Fintype.card V≤n) (S : Finset V) (r : V → ℕ) (w : Innovations n V) (M : ℕ) :
    (∀ t≤M,(0:ℝ)<S.card+(lastingCount S r (fullTape S r w) t:ℝ)-t) ↔ M<(closure (graph w.1) r S).card := by
  let T := (closure (graph w.1) r S).card
  obtain ⟨stop,alive⟩ := full_extinction hn S r w
  constructor
  · intro h
    by_contra! le
    have pos := h T le
    have z : (S.card:ℝ)+(lastingCount S r (fullTape S r w) T:ℝ)-T=0 := by exact_mod_cast stop
    exact (ne_of_gt pos) z
  · intro h t ht
    exact_mod_cast alive t (ht.trans_lt h)

/-- Error between activation and the sign of the early minimum is at most
the probability of the forbidden intermediate closure interval. -/
theorem early_sign_target_price {n : ℕ} (S : Finset (Fin n)) (P : Measure ((Fin n → ℕ) × Innovations n (Fin n)))
    [IsFiniteMeasure P] {M h : ℕ} (mh : M<h) :
    let T (z : (Fin n → ℕ) × Innovations n (Fin n)) := (closure (graph z.2.1) z.1 S).card
    let L (z : (Fin n → ℕ) × Innovations n (Fin n)) (t : ℕ) := (S.card:ℝ)+lastingCount S z.1 (fullTape S z.1 z.2) t-t
    0≤P.real {z | ∀ t≤M,0<L z t}-P.real {z | h≤T z} ∧
      P.real {z | ∀ t≤M,0<L z t}-P.real {z | h≤T z}≤P.real {z | M≤T z ∧ T z<h} := by
  intro T L
  have eq : {z | ∀ t≤M,0<L z t}={z | M<T z} := by
    ext z; exact positive_early_iff_original_size (by simp) S z.1 z.2 M
  rw [eq]
  have incl : {z | h≤T z}⊆{z | M<T z} := fun z hz => mh.trans_le hz
  have cover : {z | M<T z}⊆{z | h≤T z}∪{z | M≤T z ∧ T z<h} := by
    intro z hz
    by_cases target : h≤T z
    · exact Or.inl target
    · exact Or.inr ⟨hz.le,lt_of_not_ge target⟩
  have bound := (measureReal_mono (μ:=P) cover).trans (measureReal_union_le _ _)
  exact ⟨sub_nonneg.mpr (measureReal_mono incl),by linarith only [bound]⟩

end GTAll.ERCenter
