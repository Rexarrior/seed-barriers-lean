import GTAll.AnnealedCenteredTransform
import GTAll.ClockMoments

namespace GTAll.ERCenter
open GTAll.Rows GTAll.Clocks GTAll.Marks MeasureTheory Finset

/-- The normalized finite Bernoulli count has exactly the variance paid in
the deposition argument, including both degenerate Bernoulli parameters
and every real normalization. -/
theorem normalized_binomial_square (p : ℝ) (m : ℕ) (w : ℝ) :
    bin p m (fun k => (((k:ℝ)-m*p)/w)^2)=m*p*(1-p)/w^2 := by
  let a : ℝ := -(m*p)
  let F (j : ℕ) := (a+j)*(a+j-1)
  let G (j : ℕ) := a+j
  have rows := factorial_payoffs p m a
  have lin := affine p (-1) 0 m G
  have H : bin p m (fun j => -(G j))= -bin p m G := by simpa only [neg_one_mul,add_zero] using lin
  have comb := bin_sub p m F (fun j => -(G j))
  have scale := affine p (1/w^2) 0 m (fun j => F j- -(G j))
  rw [comb,H] at scale
  have eq : (fun k : ℕ => (((k:ℝ)-m*p)/w)^2)=(fun j : ℕ => 1/w^2*(F j- -(G j))+0) := by
    funext j; dsimp only [F,G,a]; ring
  rw [eq,scale,show bin p m F=_ from rows.2,show bin p m G=_ from rows.1]
  dsimp only [a]
  ring

theorem true_count_square_law (I : Type*) [Fintype I] (b : Measure Bool) [IsProbabilityMeasure b] (w : ℝ) :
    let p := b.real {true}
    let Z (j : ℕ) := ((j:ℝ)-Fintype.card I*p)/w
    let P := (binomLaw I b).map Z
    Integrable (fun x : ℝ => x^2) P ∧
      (∫ x : ℝ,x^2 ∂P)=Fintype.card I*p*(1-p)/w^2 := by
  intro p Z P
  have mz := measurable_of_countable Z
  have ms : Measurable (fun x : ℝ => x^2) := measurable_id.pow_const 2
  constructor
  · apply (integrable_map_measure ms.aestronglyMeasurable mz.aemeasurable).mpr
    let N (x : I → Bool) := (univ.filter (fun i => x i=true)).card
    change Integrable _ ((Measure.pi (fun _ : I => b)).map N)
    apply (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable (measurable_of_countable N).aemeasurable).mpr
    exact Integrable.of_finite
  · rw [show P=(binomLaw I b).map Z from rfl,integral_map mz.aemeasurable ms.aestronglyMeasurable,binomial_integral]
    exact normalized_binomial_square _ _ _

end GTAll.ERCenter
