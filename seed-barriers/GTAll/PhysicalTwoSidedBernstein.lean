import GTAll.PhysicalOriginalBernsteinCrossing
namespace GTAll.Clocks
open MeasureTheory Set Finset GTAll.Pairing GTAll.ClockQueue Real

theorem original_two_sided_clock_crossing {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) [Nonempty (Fin (endCount (k+1)))] (owner : Fin (endCount (k+1)) → V) (R : V → ℕ) (seed : Finset V)
    (g : ℝ → ℝ) (cg : Continuous g) (r : NNReal) {b v a : ℝ} (bp : 0≤b) (vp : 0<v) (ap : 0<a)
    (bounded : ∀ x∈Icc (0:ℝ) r,|g x|≤b) :
    let n := k+1
    let P := clockProduct (endCount n)
    P.real {w | ∃ t≤r,a < |actualJumpPay owner R seed n g t w-actualExposure owner R seed n g t w| ∧
          actualExposure owner R seed n (fun x => (g x)^2) t w≤v}≤2*exp (-a^2/(2*(v+b*a/3))) := by
  intro n P
  let X := fun j t w => actualJumpPay owner R seed n j t w-actualExposure owner R seed n j t w
  let E := fun j : ℝ → ℝ => {w | ∃ t≤r,a<X j t w ∧ actualExposure owner R seed n (fun x => (j x)^2) t w≤v}
  have plus := original_optimized_clock_crossing k owner R seed g cg r bp vp ap bounded
  have minus := original_optimized_clock_crossing k owner R seed (fun x => -g x) cg.neg r bp vp ap
    (fun x hx => by simpa only [abs_neg] using bounded x hx)
  have flip (t w) : X (fun x => -g x) t w= -X g t w := by
    have j := actual_jump_pay_const_mul owner R seed n g (-1) t w
    simp only [neg_one_mul] at j
    unfold X
    rw [j]
    unfold actualExposure
    simp only [neg_mul,intervalIntegral.integral_neg]
    ring
  apply (measureReal_mono (s₂:=E g∪E (fun x => -g x)) ?_).trans
    ((measureReal_union_le _ _).trans (by change P.real (E g)+P.real (E (fun x => -g x))≤_;linarith only [plus,minus]))
  rintro w ⟨t,tr,hit,below⟩
  change a < |X g t w| at hit
  rcases lt_abs.mp hit with up|down
  · exact Or.inl ⟨t,tr,up,below⟩
  · refine Or.inr ⟨t,tr,?_,?_⟩
    · rw [flip];linarith only [down]
    · simpa only [neg_sq] using below
end GTAll.Clocks
