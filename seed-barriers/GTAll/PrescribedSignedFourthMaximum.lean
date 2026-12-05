import GTAll.PrescribedSignedFourthMoment
namespace GTAll.Path
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι]
private def fourthFlip (A : Set ι) [DecidablePred (· ∈ A)] : Signs ι ≃ Signs ι where
  toFun ω i := if i ∈ A then !(ω i) else ω i
  invFun ω i := if i ∈ A then !(ω i) else ω i
  left_inv ω := by funext i; by_cases hi : i ∈ A <;> simp [hi]
  right_inv ω := by funext i; by_cases hi : i ∈ A <;> simp [hi]


private theorem fourthSignNeg (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]

/-- The squared path is a submartingale on the ordered sign-reveal grid.
Applying the elementary L² maximal argument to it yields a fourth moment
bound independent of the number of distinct jump times. -/
theorem gate_squared_maximal (gate : ι → ℕ) (w : ι → ℝ) (n : ℕ) :
    average (fun ω : Signs ι => (running (fun k => (signedBefore gate w ω k)^2) n)^2) ≤
    12*(∑ i,(w i)^2)^2 := by
  classical
  let R := signedBefore gate w
  let S (ω : Signs ι) (k : ℕ) := (R ω k)^2
  let M (ω : Signs ι) (k : ℕ) := running (S ω) k
  let pot (ω : Signs ι) (k : ℕ) := (M ω k)^2-2*M ω k*|S ω k|
  have scale : (0:ℝ) ≤ (Fintype.card (Signs ι) : ℝ)⁻¹ := by positivity
  have step (k : ℕ) : average (fun ω => pot ω (k+1)) ≤ average (fun ω => pot ω k) := by
    let e := fourthFlip {i | gate i=k}
    have past (ω : Signs ι) (t : ℕ) (ht : t ≤ k) : S (e ω) t = S ω t := by
      apply congrArg (fun v : ℝ => v^2)
      unfold R signedBefore
      apply sum_congr rfl; intro i _
      by_cases h : gate i<t
      · have hne : gate i ≠ k := by omega
        simp [h,e,fourthFlip,hne]
      · simp [h]
    have rm (ω : Signs ι) (t : ℕ) (ht : t ≤ k) : M (e ω) t = M ω t := by
      induction t with
      | zero => exact congrArg abs (past ω 0 (Nat.zero_le _))
      | succ t ih =>
        change max (M (e ω) t) |S (e ω) (t+1)| = _
        rw [ih (by omega),past ω _ ht]; rfl
    have refl (ω : Signs ι) : R ω (k+1)+R (e ω) (k+1)=2*R ω k := by
      unfold R signedBefore; rw [← sum_add_distrib,Finset.mul_sum]
      apply sum_congr rfl; intro i _
      rcases lt_trichotomy (gate i) k with h|h|h
      · simp [h,h.ne,h.trans (Nat.lt_succ_self _),e,fourthFlip,two_mul]
      · simp [h,e,fourthFlip,fourthSignNeg]
      · simp [Nat.not_lt.mpr (Nat.succ_le_of_lt h),h.not_lt]
    have contract (ω : Signs ι) : 2*|S ω k| ≤ |S ω (k+1)|+|S (e ω) (k+1)| := by
      simp only [S,abs_of_nonneg (sq_nonneg (R ω k)),abs_of_nonneg (sq_nonneg (R ω (k+1))),abs_of_nonneg (sq_nonneg (R (e ω) (k+1)))]
      nlinarith only [sq_nonneg (R ω (k+1)-R (e ω) (k+1)),show (R ω (k+1)+R (e ω) (k+1))^2=(2*R ω k)^2 from congrArg (fun x : ℝ => x^2) (refl ω)]
    have point (ω : Signs ι) : pot ω (k+1)+pot (e ω) (k+1) ≤ 2*pot ω k := by
      have p1 := max_step (M ω k) (S ω (k+1))
      have p2 := max_step (M (e ω) k) (S (e ω) (k+1))
      rw [rm ω k le_rfl] at p2
      change (max (M ω k) |S ω (k+1)|)^2 - 2*max (M ω k) |S ω (k+1)| *|S ω (k+1)| +
        ((max (M (e ω) k) |S (e ω) (k+1)|)^2-2*max (M (e ω) k) |S (e ω) (k+1)| *|S (e ω) (k+1)|) ≤ _
      rw [rm ω k le_rfl]; dsimp only [pot]
      nlinarith only [p1,p2,mul_le_mul_of_nonneg_left (contract ω) (running_nonneg (S ω) k)]
    have sum := Finset.sum_le_sum (s := univ) (fun ω _ => point ω)
    rw [sum_add_distrib,e.sum_comp (fun ω => pot ω (k+1)),← Finset.mul_sum] at sum
    unfold average
    apply mul_le_mul_of_nonneg_left _ scale
    linarith only [sum]
  have neg (k : ℕ) : average (fun ω => pot ω k) ≤ 0 := by
    induction k with
    | zero => simp [pot,M,S,R,running,signedBefore,average]
    | succ k ih => exact (step k).trans ih
  let v (i : ι) := if gate i < n then w i else 0
  have last (ω : Signs ι) : R ω n = ∑ i,sign (ω i)*v i := by
    unfold R signedBefore; apply sum_congr rfl; intro i _; simp [v,mul_ite]
  have fourth := (signed_fourth_moment v univ).2
  have final (ω : Signs ι) : (S ω n)^2=(∑ i,sign (ω i)*v i)^4 := by rw [show S ω n=(R ω n)^2 from rfl,last]; ring
  have energy : average (fun ω => (S ω n)^2)≤3*(∑ i,(v i)^2)^2 := by
    simp_rw [final]; rw [fourth]
    have non' : 0≤∑ i,(v i)^4 := sum_nonneg (fun i _ => by positivity)
    linarith only [non']
  have bound : ∑ i,(v i)^2 ≤ ∑ i,(w i)^2 := by
    apply sum_le_sum; intro i _; dsimp [v]; split_ifs <;> simp [sq_nonneg]
  have point (ω : Signs ι) : (M ω n)^2 ≤ 2*pot ω n+4*(S ω n)^2 := by
    dsimp [pot]; nlinarith only [sq_nonneg (M ω n-2*|S ω n|),sq_abs (S ω n)]
  have sum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := univ) (fun ω _ => point ω)) scale
  simp only [sum_add_distrib,← Finset.mul_sum] at sum
  have station := neg n
  unfold average at station energy ⊢
  change _ * (∑ ω,M ω n ^ 2) ≤ _
  nlinarith only [sum,station,energy,pow_le_pow_left₀ (sum_nonneg fun i _ => sq_nonneg (v i)) bound 2]

end GTAll.Path
