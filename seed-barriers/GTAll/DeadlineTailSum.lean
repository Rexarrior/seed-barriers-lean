import GTAll.DeadlineDiscreteExponents
import GTAll.DeadlineDecay

namespace GTAll.Quenched
open Real

/-- Combining the actual four finite tails yields the two-exponential error
form with one union over the original service ranks. No independence between
clock endpoints, row families or the exceptional events is used. -/
theorem four_tails_to_deadline_error {n u R d ℓ c₇ c₈ x y z w : ℝ}
    (nn : 0≤n) (_un : 0≤u) (_rn : 0≤R) (uf : u≤n) (rf : R≤n)
    (lowU : c₇*n/(d^5*ℓ^10)≤x) (lowJ : c₇*n/(d^5*ℓ^10)≤y)
    (lowH : c₇*n/(d^5*ℓ^10)≤z) (clock : c₈*n/(d^4*ℓ^2)≤w) :
    (2*(u+1)*exp (-x)+(2*(R+1)*exp (-y)+2*exp (-z)))+4*exp (-w)≤
      6*(n+1)*exp (-c₇*n/(d^5*ℓ^10))+4*exp (-c₈*n/(d^4*ℓ^2)) := by
  let E := exp (-(c₇*n/(d^5*ℓ^10)))
  have A : 2*(u+1)*exp (-x)≤2*(n+1)*E := mul_le_mul (by linarith) (exp_le_exp.mpr (neg_le_neg lowU)) (exp_pos _).le (by linarith)
  have B : 2*(R+1)*exp (-y)≤2*(n+1)*E := mul_le_mul (by linarith) (exp_le_exp.mpr (neg_le_neg lowJ)) (exp_pos _).le (by linarith)
  have C : 2*exp (-z)≤2*(n+1)*E := mul_le_mul (by linarith) (exp_le_exp.mpr (neg_le_neg lowH)) (exp_pos _).le (by linarith)
  have W := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg clock)) (by norm_num : (0:ℝ)≤4)
  dsimp [E] at A B C
  simp only [neg_mul,neg_div] at *
  linarith only [A,B,C,W]

end GTAll.Quenched
