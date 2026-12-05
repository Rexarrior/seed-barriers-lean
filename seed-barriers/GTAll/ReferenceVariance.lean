import GTAll.HitPolynomial

namespace GTAll.Quenched
open Finset

/-- Error in the variance of a component-hit indicator at any integer rank.
This retains the linear contact probability, even at zero service rank. -/
theorem column_hit_variance_error {p : ℝ} (hp : 0≤p) (p1 : p≤1) (m : ℕ) :
    let s := (1-p)^m
    0≤(m:ℝ)*p-s*(1-s) ∧ (m:ℝ)*p-s*(1-s)≤3*((m:ℝ)*p)^2/2 := by
  let b := 1-(1-p)^m
  have ub : b≤(m:ℝ)*p := (hit_polynomial hp p1 m).1
  have lb : (m:ℝ)*p-(m:ℝ)*((m:ℝ)-1)*p^2/2≤b := (hit_polynomial hp p1 m).2.1
  have nn : 0≤b := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p1) (sub_le_self _ hp))
  have sq := mul_self_le_mul_self nn ub
  have cost : 0≤(m:ℝ)*p^2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have eq : (1-p)^m=1-b := by dsimp only [b]; ring
  change 0≤(m:ℝ)*p-(1-p)^m*b ∧ (m:ℝ)*p-(1-p)^m*b≤_
  rw [eq]
  constructor
  · nlinarith only [ub,sq_nonneg b]
  · calc _ = ((m:ℝ)*p-b)+b*b := by ring
         _ ≤ (m:ℝ)*((m:ℝ)-1)*p^2/2 + ((m:ℝ)*p)*((m:ℝ)*p) :=
           add_le_add (by linarith only [lb]) sq
         _ = 3*((m:ℝ)*p)^2/2-(m:ℝ)*p^2/2 := by ring
         _ ≤ _ := sub_le_self _ (div_nonneg cost (by norm_num))

/-- Uniform comparison of the unseeded variance sum with the unseeded
cubic mass. The relative error uses only the largest component exposure. -/
theorem reference_variance_sum {C : Type*} (U : Finset C) (z : C → ℕ)
    (h : ℕ) {p δ : ℝ} (hp : 0≤p) (p1 : p≤1) (maxContact : ∀ c∈U,p*h*z c≤δ) :
    let s c := (1-p)^(h*z c)
    let mass := p*h*∑ c∈U,(z c:ℝ)^3
    let variance := ∑ c∈U,(z c:ℝ)^2*s c*(1-s c)
    0≤mass-variance ∧ mass-variance≤(3*δ/2)*mass := by
  let s c := (1-p)^(h*z c)
  let delta c := (z c:ℝ)^2*(p*h*z c-s c*(1-s c))
  have each (c) (mem : c∈U) : 0≤delta c ∧ delta c≤(3*δ/2)*(p*h*(z c:ℝ)^3) := by
    obtain ⟨lo,up⟩ := column_hit_variance_error hp p1 (h*z c)
    rw [Nat.cast_mul] at lo up
    have id : (h:ℝ)*(z c:ℝ)*p=p*h*z c := by ring
    rw [id] at lo up
    have cn : 0≤p*h*z c := mul_nonneg (mul_nonneg hp (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have cap := mul_le_mul_of_nonneg_right (maxContact c mem) cn
    have price : 3*(p*h*z c)^2/2≤3*δ*(p*h*z c)/2 := by nlinarith only [cap]
    exact ⟨mul_nonneg (sq_nonneg _) lo,(mul_le_mul_of_nonneg_left (up.trans price) (sq_nonneg (z c:ℝ))).trans_eq (by ring)⟩
  dsimp only
  have eq : p*h*∑ c∈U,(z c:ℝ)^3 - ∑ c∈U,(z c:ℝ)^2*s c*(1-s c)=∑ c∈U,delta c := by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro c _
    dsimp only [delta]; ring
  change 0≤p*h*∑ c∈U,(z c:ℝ)^3 - ∑ c∈U,(z c:ℝ)^2*s c*(1-s c) ∧ _ 
  rw [eq]
  refine ⟨sum_nonneg (fun c hc => (each c hc).1),?_⟩
  rw [mul_sum,mul_sum]
  exact sum_le_sum (fun c hc => (each c hc).2)

end GTAll.Quenched
