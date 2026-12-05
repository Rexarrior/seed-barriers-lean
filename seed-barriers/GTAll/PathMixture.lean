import GTAll.PathSigns

namespace GTAll.Path

open Finset
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Integrating a coordinate against the product of finite probability weights. -/
theorem gate_marginal (p : ι → κ → ℝ) (hp : ∀ i, ∑ a,p i a=1)
    (i : ι) (H : κ → ℝ) :
    ∑ g : ι → κ, (∏ j,p j (g j))*H (g i) = ∑ a,p i a*H a := by
  let v (j : ι) (a : κ) := p j a*(if j=i then H a else 1)
  have factor (g : ι → κ) : ∏ j,v j (g j)=(∏ j,p j (g j))*H (g i) := by
    dsimp only [v]
    rw [Finset.prod_mul_distrib]
    simp
  rw [← Finset.sum_congr rfl (fun g _ => factor g),← Fintype.prod_sum v]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have other : ∏ j ∈ (univ.erase i), ∑ a,v j a = 1 := by
    apply Finset.prod_eq_one; intro j hj
    simp [v,(mem_erase.mp hj).1,hp]
  rw [other,one_mul]
  simp [v]

theorem square_weighted (p x : κ → ℝ) (hp : ∀ a,0 ≤ p a) (hone : ∑ a,p a=1) :
    (∑ a,p a*x a)^2 ≤ ∑ a,p a*(x a)^2 := by
  let m := ∑ a,p a*x a
  have expand (a : κ) : p a*(x a-m)^2 = p a*(x a)^2-2*m*(p a*x a)+m^2*p a := by ring
  have energy := Finset.sum_nonneg (s := univ)
    (fun a _ => mul_nonneg (hp a) (sq_nonneg (x a-m)))
  simp only [expand,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,hone,mul_one] at energy
  change m^2 ≤ _
  change 0 ≤ _-2*m*m+m^2 at energy
  linarith only [energy, sq (m)]

/-- A nondecreasing path on a finite time grid is the mean of weighted single jumps.
    The last gate carries all residual probability, including when the path vanishes. -/
theorem path_gates (f : ℕ → ℝ) (n : ℕ) (h0 : f 0=0)
    (hm : ∀ j<n,f j ≤ f (j+1)) :
    ∃ p : Fin (n+1) → ℝ, (∀ j,0 ≤ p j) ∧ (∑ j,p j=1) ∧
      ∀ t≤n, (∑ j, p j*(if j.val<t then f n else 0))=f t := by
  have mono {a b : ℕ} (hab : a≤b) (hb : b≤n) : f a ≤ f b := by
    induction b with
    | zero => simp [Nat.le_zero.mp hab]
    | succ b ih =>
      rcases Nat.le_succ_iff.mp hab with h|rfl
      · exact (ih h (by omega)).trans (hm b (by omega))
      · exact le_rfl
  have fn : 0 ≤ f n := h0 ▸ mono (Nat.zero_le n) le_rfl
  let p (j : Fin (n+1)) : ℝ :=
    if j.val<n then (f (j.val+1)-f j.val)/f n else if f n=0 then 1 else 0
  refine ⟨p, ?_, ?_, ?_⟩
  · intro j; dsimp [p]; split_ifs with h <;> first | positivity | exact div_nonneg (sub_nonneg.mpr (hm _ h)) fn
  · have partialSum : ∑ j : Fin n, p j.castSucc = (f n-f 0)/f n := by
      simp only [p,Fin.coe_castSucc,Fin.isLt,if_true,← Finset.sum_div]
      congr 1
      rw [Finset.sum_fin_eq_sum_range (fun j => f (j+1)-f j), ← Finset.sum_range_sub f n]
      apply sum_congr rfl; intro j hj; simp [mem_range.mp hj]
    rw [Fin.sum_univ_castSucc,partialSum]
    by_cases z : f n=0 <;> simp [p,h0,z]
  · intro t ht
    have cdf (k : ℕ) (hk : k≤n) : (∑ j : Fin (n+1), p j*(if j.val<k then f n else 0))=f k := by
      induction k with
      | zero => simp [h0]
      | succ k ih =>
        let i : Fin (n+1) := ⟨k,by omega⟩
        have split (j : Fin (n+1)) :
            p j*(if j.val<k+1 then f n else 0) =
            p j*(if j.val<k then f n else 0)+(if j=i then p i*f n else 0) := by
          rcases lt_trichotomy j.val k with h|h|h
          · have ne : j≠i := by intro he; exact h.ne (congrArg Fin.val he)
            simp [h,ne,h.trans (Nat.lt_succ_self _)]
          · have eq : j=i := Fin.ext h
            simp [eq,i]
          · have ne : j≠i := by intro he; exact h.ne' (congrArg Fin.val he)
            simp [ne,h.not_lt,Nat.not_lt.mpr (Nat.succ_le_of_lt h)]
        simp only [split,sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true,ih (by omega)]
        have kn : k<n := by omega
        by_cases z : f n=0
        · have a := mono (Nat.zero_le k) (by omega)
          have b := mono (a:=k+1) hk le_rfl
          have c := hm k kn
          simp [z]; linarith only [a,b,c,h0,z]
        · simp [p,i,kn,z]
    exact cdf t ht

end GTAll.Path
