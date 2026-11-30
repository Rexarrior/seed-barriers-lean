import GTAll.PathMixture

namespace GTAll.Path

open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι]

theorem running_attained (S : ℕ → ℝ) (n : ℕ) :
    ∃ t≤n, running S n=|S t| := by
  induction n with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    rcases le_total (running S n) |S (n+1)| with h|h
    · exact ⟨n+1,le_rfl,max_eq_right h⟩
    · obtain ⟨t,ht,he⟩ := ih
      exact ⟨t,Nat.le_succ_of_le ht,(max_eq_left h).trans he⟩

/-- Deterministic signed path maximal inequality, for every finite time grid
    and arbitrary real nondecreasing row paths on that grid. -/
theorem signed_grid (f : ι → ℕ → ℝ) (n : ℕ) (zero : ∀ i,f i 0=0)
    (mono : ∀ i k,k<n → f i k≤f i (k+1)) :
    average (fun ω : Signs ι => (running (fun t => ∑ i,sign (ω i)*f i t) n)^2) ≤
      4*∑ i,(f i n)^2 := by
  choose p nonneg norm repr using fun i => path_gates (f i) n (zero i) (mono i)
  let mass (g : ι → Fin (n+1)) := ∏ i,p i (g i)
  have prob : ∑ g,mass g = 1 := by simp [mass,← Fintype.prod_sum,norm]
  have pos (g : ι → Fin (n+1)) : 0≤mass g := Finset.prod_nonneg (fun i _ => nonneg i _)
  let S (g : ι → Fin (n+1)) := signedBefore (fun i => (g i).val) (fun i => f i n)
  have bary (ω : Signs ι) (t : ℕ) (ht : t≤n) :
      ∑ g,mass g*S g ω t = ∑ i,sign (ω i)*f i t := by
    simp only [S,signedBefore,Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    have move (g : ι → Fin (n+1)) :
        mass g*(if (g i).val<t then sign (ω i)*f i n else 0) =
          sign (ω i)*(mass g*(if (g i).val<t then f i n else 0)) := by
      split_ifs <;> ring
    simp only [move,← Finset.mul_sum,mass]
    rw [gate_marginal p norm i (fun j => if j.val<t then f i n else 0), repr i t ht]
  have point (ω : Signs ι) :
      (running (fun t => ∑ i,sign (ω i)*f i t) n)^2 ≤
        ∑ g,mass g*(running (S g ω) n)^2 := by
    obtain ⟨t,ht,he⟩ := running_attained (fun t => ∑ i,sign (ω i)*f i t) n
    rw [he,sq_abs,← bary ω t ht]
    apply (square_weighted mass (fun g => S g ω t) pos prob).trans
    apply sum_le_sum; intro g _
    apply mul_le_mul_of_nonneg_left _ (pos g)
    rw [← sq_abs (S g ω t)]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_running _ ht) 2
  have cond (g : ι → Fin (n+1)) := gate_maximal (fun i => (g i).val) (fun i => f i n) n
  let c := (Fintype.card (Signs ι) : ℝ)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun ω _ => point ω)) hc).trans
  rw [sum_comm,Finset.mul_sum]
  calc
    _ = ∑ g,mass g*average (fun ω => (running (S g ω) n)^2) := by
      apply sum_congr rfl; intro g _
      rw [← Finset.mul_sum]; unfold average c; ring
    _ ≤ ∑ g,mass g*(4*∑ i,(f i n)^2) := Finset.sum_le_sum (fun g _ =>
      mul_le_mul_of_nonneg_left (cond g) (pos g))
    _ = _ := by rw [← sum_mul,prob,one_mul]

end GTAll.Path
