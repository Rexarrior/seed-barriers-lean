import GTAll.PoissonResponse
import GTAll.CubicTangent

namespace GTAll.ERCenter

open GTAll.Rows

theorem response_difference {g : ℕ → ℝ} {C : ℝ} (hg : ∀ n,|g n|≤C) (x : ℝ) :
    response (delta g) x=response (fun j => g (j+1)) x-response g x := by
  unfold response series
  rw [← mul_sub,← (series_summable (fun j => hg (j+1)) x).tsum_sub (series_summable hg x)]
  congr 2; funext j; simp only [term,delta]; ring

private theorem delta_two {g : ℕ → ℝ} (h : ∀ j,g j∈Set.Icc (0:ℝ) 1) (j : ℕ) :
    delta (delta g) j ∈ Set.Icc (-2:ℝ) 2 := by
  dsimp [delta]; constructor <;> linarith [(h j).1,(h j).2,(h (j+1)).1,(h (j+1)).2,(h (j+1+1)).1,(h (j+1+1)).2]

/-- One Euler step comparing the Bernoulli update with Poisson time evolution. -/
theorem poisson_euler {g : ℕ → ℝ} (h : ∀ j,g j∈Set.Icc (0:ℝ) 1)
    {x p : ℝ} (hx : 0≤x) (hp : 0≤p) :
    |response g (x+p)-((1-p)*response g x+p*response (fun j => g (j+1)) x)|≤p^2 := by
  have hg (j : ℕ) : |g j|≤1 := by rw [abs_of_nonneg (h j).1]; exact (h j).2
  by_cases hz : p=0
  · simp [hz]
  have hp' : 0<p := lt_of_le_of_ne hp (Ne.symm hz)
  obtain ⟨y,hy,eq⟩ := GTAll.CubicFold.tangent_open (A:=x-1) (R:=x+p+1) (s:=x) (z:=x+p)
    (fun z _ => response_deriv hg z) (fun z _ => response_deriv (GTAll.Prescribed.abs_delta hg 1) z)
    ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
  have above : x<y := by simpa [min_eq_left (by linarith : x≤x+p)] using hy.1
  have hy0 := hx.trans above.le
  have bd := response_range (fun j => (delta_two h j).1) (fun j => (delta_two h j).2) hy0
  rw [response_difference hg] at eq
  simp only [Function.iterate_one,add_sub_cancel_left] at eq
  have iden : response g (x+p)-((1-p)*response g x+p*response (fun j => g (j+1)) x) =
      response (delta (delta g)) y*(p^2/2) := by linear_combination eq
  rw [iden,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤p^2/2)]
  have b := mul_le_mul_of_nonneg_right (abs_le.mpr bd) (by positivity : (0:ℝ)≤p^2/2)
  linarith only [b]

/-- Binomial–Poisson comparison with the manuscript constant, for every bounded payoff in [0,1]. -/
theorem binomial_poisson {p : ℝ} (hp : 0≤p) (hp' : p≤1) (t : ℕ) (g : ℕ → ℝ)
    (h : ∀ j,g j∈Set.Icc (0:ℝ) 1) : |bin p t g-response g (t*p)|≤t*p^2 := by
  induction t generalizing g with
  | zero => simp [bin,response_zero]
  | succ t ih =>
    let x := (t:ℝ)*p
    let k := fun j => g (j+1)
    have f := ih g h
    have s := ih k (fun j => h (j+1))
    have step := poisson_euler h (mul_nonneg (Nat.cast_nonneg t) hp) hp
    have diff : bin p (t+1) g-response g ((t+1)*p) =
        ((1-p)*(bin p t g-response g x)+p*(bin p t k-response k x))-
          (response g (x+p)-((1-p)*response g x+p*response k x)) := by
      simp only [bin,add_mul,one_mul]; dsimp [x,k]; ring
    rw [Nat.cast_succ,diff]
    apply (abs_sub _ _).trans
    have m : |(1-p)*(bin p t g-response g x)+p*(bin p t k-response k x)| ≤
        (1-p)*(t*p^2)+p*(t*p^2) := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg (sub_nonneg.mpr hp')]
      exact add_le_add (mul_le_mul_of_nonneg_left f (sub_nonneg.mpr hp')) (mul_le_mul_of_nonneg_left s hp)
    change |response g (x+p)-((1-p)*response g x+p*response k x)|≤_ at step
    nlinarith only [m,step]

end GTAll.ERCenter
