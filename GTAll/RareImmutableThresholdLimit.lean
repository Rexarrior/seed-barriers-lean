import GTAll.WindowThresholdImmunity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
namespace GTAll.ERCenter
open Set Finset Filter Topology MeasureTheory Real

/-- A mass 1/n at the unattainable threshold n leaves the exact
Poisson zero-count factor after removing any o(n) private seeds. -/
theorem rare_threshold_no_nonseed_limit (a : ℕ → ℕ) (le : ∀ᶠ n in atTop,a n≤n)
    (thin : Tendsto (fun n => (a n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (1-1/(n:ℝ))^(n-a n)) atTop (𝓝 (exp (-1))) := by
  have base : Tendsto (fun n : ℕ => (1-1/(n:ℝ))^n) atTop (𝓝 (exp (-1))) := by
    simpa only [neg_div,sub_eq_add_neg] using tendsto_one_plus_div_pow_exp (-1)
  have ratio : Tendsto (fun n : ℕ => 1-(a n:ℝ)/n) atTop (𝓝 1) := by
    simpa only [sub_zero] using thin.const_sub 1
  have lim := base.rpow ratio (Or.inl (exp_pos _).ne')
  rw [rpow_one] at lim
  apply lim.congr'
  filter_upwards [le,eventually_gt_atTop 1] with n hn nz
  have nr : 1<(n:ℝ) := by exact_mod_cast nz
  have pp : 0≤1-1/(n:ℝ) := sub_nonneg.mpr ((div_le_one (by linarith only [nr])).mpr nr.le)
  rw [←rpow_natCast (1-1/(n:ℝ)) n,←rpow_mul pp,←rpow_natCast (1-1/(n:ℝ)) (n-a n),Nat.cast_sub hn]
  congr 1
  field_simp

/-- Above every simple graph and fixed seed set, the upper bound on
complete activation has the stated asymptotic constant. The atom condition
can be relaxed to at least 1/n of total threshold mass at or above n. -/
theorem rare_immutable_full_activation_price (S : ∀ n,Finset (Fin n)) (G : ∀ n,SimpleGraph (Fin n))
    [∀ n,DecidableRel (G n).Adj] (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (atom : ∀ᶠ n : ℕ in atTop,1/(n:ℝ)≤(ν n).real (Ici n))
    (thin : Tendsto (fun n : ℕ => ((S n).card:ℝ)/n) atTop (𝓝 0)) :
    ∀ ε>0,∀ᶠ n in atTop,(Measure.pi (fun _ : Fin n => ν n)).real
      {r | n≤(closure (G n) r (S n)).card} < exp (-1)+ε := by
  intro ε ep
  have lim := rare_threshold_no_nonseed_limit (fun n => (S n).card)
    (.of_forall (fun n => by simpa only [Fintype.card_fin] using (S n).card_le_univ)) thin
  filter_upwards [atom,lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ ep))] with n mass small
  exact ((uniform_graph_full_obstruction (S n) (G n) (ν n)).trans (pow_le_pow_left₀
    (sub_nonneg.mpr measureReal_le_one) (sub_le_sub_left mass 1) _)).trans_lt small
end GTAll.ERCenter
