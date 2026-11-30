import GTAll.PrescribedSignedFourthMaximum
import GTAll.PathPair
namespace GTAll.Path
open Finset
variable {ι : Type*} [Fintype ι]
open scoped Classical

theorem running_square_identity (R : ℕ → ℝ) (n : ℕ) :
    running (fun k => (R k)^2) n=(running R n)^2 := by
  obtain ⟨i,hi,hit⟩ := running_attained (fun k => (R k)^2) n
  obtain ⟨j,hj,hmax⟩ := running_attained R n
  apply le_antisymm
  · rw [hit,abs_of_nonneg (sq_nonneg _),←sq_abs (R i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_running R hi) 2
  · rw [hmax,sq_abs,←abs_of_nonneg (sq_nonneg (R j))]
    exact le_running (fun k => (R k)^2) hj

theorem gate_fourth_maximal (gate : ι → ℕ) (w : ι → ℝ) (n : ℕ) :
    average (fun s : Signs ι => (running (signedBefore gate w s) n)^4)≤12*(∑ i,(w i)^2)^2 := by
  simpa only [running_square_identity,←pow_mul] using gate_squared_maximal gate w n

/-- Fourth moment of the running maximum for the difference of two signed
single-jump paths. Both copies use exactly the same independent signs. -/
theorem gate_pair_fourth_maximal (g h : ι → ℕ) (w v : ι → ℝ) (n : ℕ) :
    average (fun s : Signs ι => (running (fun k => signedBefore g w s k-signedBefore h v s k) n)^4)≤
      96*((∑ i,(w i)^2)^2+(∑ i,(v i)^2)^2) := by
  let S := signedBefore g w
  let T := signedBefore h v
  have point (s : Signs ι) : (running (fun k => S s k-T s k) n)^4 ≤
        8*((running (S s) n)^4+(running (T s) n)^4) := by
    have hs := running_sub (S s) (T s) n
    have lifted := pow_le_pow_left₀ (sq_nonneg _) hs 2
    nlinarith only [lifted,sq_nonneg ((running (S s) n)^2-(running (T s) n)^2)]
  have pos : 0≤(Fintype.card (Signs ι):ℝ)⁻¹ := by positivity
  have sum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=univ) (fun s _ => point s)) pos
  simp only [←Finset.mul_sum,sum_add_distrib] at sum
  have one := gate_fourth_maximal g w n
  have two := gate_fourth_maximal h v n
  change average (fun s => (running (S s) n)^4)≤_ at one
  change average (fun s => (running (T s) n)^4)≤_ at two
  change average (fun s => (running (fun k => S s k-T s k) n)^4)≤_
  unfold average at one two ⊢
  linarith only [sum,one,two]
end GTAll.Path
