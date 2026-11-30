import GTAll.LayerCost
import GTAll.PhaseEnergy

namespace GTAll.Energy
open Finset GTAll.Revealment
open Classical

/-- Combine two unconditional second moments with a cap event tested on
    the forced upper input. The exceptional term is left as a probability
    at this fixed numerical delay, prior to integration. -/
theorem phase_from_responses {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0<p) (h1 : p<1) (t w α : ℝ) (field : Bits ι → ℝ)
    (N R : ι → Bits ι → ℝ) (fails : ι → Bits ι → Prop)
    (identity : ∀ e x,¬fails e x → field (Function.update x e true)-field (Function.update x e false)=α*(N e x+R e x))
    {Bn Br : ℝ} (nBound : ∑ e,p*(1-p)*expect (fun _ => p) (fun x => (N e x)^2) ≤ Bn)
    (rBound : ∑ e,p*(1-p)*expect (fun _ => p) (fun x => (R e x)^2) ≤ Br) :
    dirichlet (fun _ => p) (fun x => unitPhase t w (field x)) ≤
      2*(t*α/w)^2*(Bn+Br)+∑ e,p*(1-p)*expect (fun _ => p) (fun x => if fails e x then 4 else 0) := by
  let D := 2*(t*α/w)^2
  have hd : 0≤D := mul_nonneg (by norm_num) (sq_nonneg _)
  have pull (k : ℝ) (f : Bits ι → ℝ) :
      expect (fun _ => p) (fun x => k*f x)=k*expect (fun _ => p) f := by
    simp only [GTAll.Revealment.expect,mul_sum]; apply sum_congr rfl; intro x _; ring
  let jump (e : ι) (x : Bits ι) := ‖unitPhase t w (field (Function.update x e true))-
      unitPhase t w (field (Function.update x e false))‖
  have point (e x) : (jump e x)^2 ≤ D*((N e x)^2+(R e x)^2)+(if fails e x then 4 else 0) := by
    by_cases cap : fails e x
    · rw [if_pos cap]
      have bound : jump e x ≤ 2 := phase_distance_cap _ _ _ _
      have nn : 0≤jump e x := norm_nonneg _
      have sqb := pow_le_pow_left₀ nn bound 2
      linarith [mul_nonneg hd (add_nonneg (sq_nonneg (N e x)) (sq_nonneg (R e x)))]
    · rw [if_neg cap,add_zero]
      have bound := phase_distance t w (field (Function.update x e true)) (field (Function.update x e false))
      rw [identity e x cap] at bound
      have sqb := pow_le_pow_left₀ (norm_nonneg _) bound 2
      rw [sq_abs,show t*(α*(N e x+R e x))/w=(t*α/w)*(N e x+R e x) by ring,mul_pow] at sqb
      exact sqb.trans (by dsimp only [D]; nlinarith [mul_nonneg (sq_nonneg (t*α/w)) (sq_nonneg (N e x-R e x))])
  have step (e : ι) := expect_mono (fun _ : ι => p) (fun _ => ⟨hp,h1⟩) (point e)
  have h (e : ι) : p*(1-p)*expect (fun _ => p) (fun x => (jump e x)^2) ≤
      D*(p*(1-p)*expect (fun _ => p) (fun x => (N e x)^2)+p*(1-p)*expect (fun _ => p) (fun x => (R e x)^2))+
      p*(1-p)*expect (fun _ => p) (fun x => if fails e x then 4 else 0) := by
    have hh := step e
    rw [expect_add,pull,expect_add] at hh
    exact (mul_le_mul_of_nonneg_left hh (mul_nonneg hp.le (sub_nonneg.mpr h1.le))).trans_eq (by ring)
  apply (sum_le_sum (fun e _ => h e)).trans
  rw [sum_add_distrib,←mul_sum,sum_add_distrib]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add nBound rBound) hd) _

end GTAll.Energy
