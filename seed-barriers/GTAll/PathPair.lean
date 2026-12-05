import GTAll.PathGrid

namespace GTAll.Path

open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι]

theorem running_sub (S T : ℕ → ℝ) (n : ℕ) :
    (running (fun t => S t-T t) n)^2 ≤ 2*((running S n)^2+(running T n)^2) := by
  obtain ⟨t,ht,eq⟩ := running_attained (fun t => S t-T t) n
  rw [eq]
  have ab : |S t-T t| ≤ running S n + running T n :=
    (abs_sub _ _).trans (add_le_add (le_running _ ht) (le_running _ ht))
  have sqle := pow_le_pow_left₀ (abs_nonneg _) ab 2
  nlinarith only [sqle,sq_nonneg (running S n-running T n)]

theorem signed_pair (f g : ι → ℕ → ℝ) (n : ℕ) (zf : ∀ i,f i 0=0) (zg : ∀ i,g i 0=0)
    (mf : ∀ i k,k<n → f i k≤f i (k+1)) (mg : ∀ i k,k<n → g i k≤g i (k+1)) :
    average (fun b : Signs ι => (running (fun t => ∑ i,sign (b i)*(f i t-g i t)) n)^2) ≤
      8*((∑ i,(f i n)^2)+(∑ i,(g i n)^2)) := by
  let S (b : Signs ι) (t : ℕ) := ∑ i,sign (b i)*f i t
  let T (b : Signs ι) (t : ℕ) := ∑ i,sign (b i)*g i t
  have one := signed_grid f n zf mf
  have two := signed_grid g n zg mg
  change average (fun b => (running (S b) n)^2) ≤ _ at one
  change average (fun b => (running (T b) n)^2) ≤ _ at two
  simp only [mul_sub,sum_sub_distrib]
  change average (fun b => (running (fun t => S b t-T b t) n)^2) ≤ _
  have pos : 0≤(Fintype.card (Signs ι) : ℝ)⁻¹ := by positivity
  have summed := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=univ)
    (fun b _ => running_sub (S b) (T b) n)) pos
  simp only [← Finset.mul_sum,sum_add_distrib] at summed
  unfold average at one two ⊢
  nlinarith only [summed,one,two]

end GTAll.Path
