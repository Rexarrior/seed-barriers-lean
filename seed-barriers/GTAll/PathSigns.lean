import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import GTAll.Center

namespace GTAll.Path
open Finset
open scoped Classical

/-- Ordinary expectation over all independent fair sign assignments on a finite index set. -/
noncomputable def average {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, f ω

def sign (b : Bool) : ℝ := if b then 1 else -1

variable {ι : Type*} [Fintype ι]
abbrev Signs (ι : Type*) := ι → Bool

private def flip (A : Set ι) [DecidablePred (· ∈ A)] : Signs ι ≃ Signs ι where
  toFun ω i := if i ∈ A then !(ω i) else ω i
  invFun ω i := if i ∈ A then !(ω i) else ω i
  left_inv ω := by funext i; by_cases hi : i ∈ A <;> simp [hi]
  right_inv ω := by funext i; by_cases hi : i ∈ A <;> simp [hi]

private theorem flip_avg {Ω : Type*} [Fintype Ω] (e : Ω ≃ Ω) (f : Ω → ℝ) :
    average (fun x => f (e x))=average f := by
  unfold average; rw [e.sum_comp]

private theorem sign_neg (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]

theorem sign_orthogonal (i j : ι) :
    average (fun ω : Signs ι => sign (ω i)*sign (ω j)) = if i=j then 1 else 0 := by
  classical
  by_cases h : i=j
  · subst j
    have eq : (fun ω : Signs ι => sign (ω i)*sign (ω i)) = fun _ => 1 := by
      funext ω; cases hi : ω i <;> simp [hi,sign]
    rw [eq,if_pos rfl]
    simp [average,nsmul_eq_mul, Fintype.card_ne_zero]
  · rw [if_neg h]
    let e := flip ({i} : Set ι)
    have tmp := flip_avg e (fun ω : Signs ι => sign (ω i)*sign (ω j))
    have identity (ω : Signs ι) : sign (e ω i)*sign (e ω j) = -(sign (ω i)*sign (ω j)) := by
      simp [e,flip,Ne.symm h,sign_neg]
    change average (fun ω => sign (e ω i)*sign (e ω j))=_ at tmp
    simp only [identity,average,sum_neg_distrib,mul_neg] at tmp ⊢
    linarith

theorem sign_variance (w : ι → ℝ) :
    average (fun ω : Signs ι => (∑ i,sign (ω i)*w i)^2)=∑ i,(w i)^2 := by
  classical
  have iden (ω : Signs ι) : (∑ i,sign (ω i)*w i)^2 =
      ∑ i,∑ j,(w i*w j)*(sign (ω i)*sign (ω j)) := by
    rw [pow_two,Finset.sum_mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; ring
  have avgSum (a : ι → Signs ι → ℝ) :
      average (fun ω => ∑ k,a k ω)=∑ k,average (a k) := by
    unfold average; rw [sum_comm,Finset.mul_sum]
  simp only [iden]
  rw [avgSum (fun i ω => ∑ j,(w i*w j)*(sign (ω i)*sign (ω j)))]
  apply sum_congr rfl
  intro i _
  rw [avgSum (fun j ω => (w i*w j)*(sign (ω i)*sign (ω j)))]
  have eq (j : ι) : average (fun ω : Signs ι => w i*w j*(sign (ω i)*sign (ω j))) =
      w i*w j*(if i=j then 1 else 0) := by
    rw [← sign_orthogonal]; unfold average; rw [← Finset.mul_sum]; ring
  simp [eq,pow_two]

noncomputable def running (S : ℕ → ℝ) : ℕ → ℝ
  | 0 => |S 0|
  | n+1 => max (running S n) |S (n+1)|

theorem running_nonneg (S : ℕ → ℝ) (n : ℕ) : 0 ≤ running S n := by
  cases n with
  | zero => exact abs_nonneg _
  | succ n => exact (abs_nonneg _).trans (le_max_right _ _)

theorem le_running (S : ℕ → ℝ) {i n : ℕ} (hi : i ≤ n) : |S i| ≤ running S n := by
  induction n with
  | zero => simp [Nat.le_zero.mp hi,running]
  | succ n ih =>
    rcases Nat.le_succ_iff.mp hi with h|rfl
    · exact (ih h).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- Clipping the updated absolute sum to the running maximum gives a
    one-step deterministic L² maximal inequality. -/
theorem max_step (m v : ℝ) :
    (max m |v|)^2-2*max m |v| *|v| ≤ m^2-2*m*|v| := by
  rcases le_total m |v| with h | h
  · rw [max_eq_right h]; nlinarith only [sq_nonneg (m-|v|)]
  · rw [max_eq_left h]

/-- The value at rank k, before all signs whose gate equals k. -/
noncomputable def signedBefore (gate : ι → ℕ) (w : ι → ℝ) (ω : Signs ι) (k : ℕ) :=
  ∑ i, if gate i < k then sign (ω i)*w i else 0

theorem gate_maximal (gate : ι → ℕ) (w : ι → ℝ) (n : ℕ) :
    average (fun ω : Signs ι => (running (signedBefore gate w ω) n)^2) ≤
    4*∑ i,(w i)^2 := by
  classical
  let S := signedBefore gate w
  let M (ω : Signs ι) (k : ℕ) := running (S ω) k
  let pot (ω : Signs ι) (k : ℕ) := (M ω k)^2-2*M ω k*|S ω k|
  have scale : (0:ℝ) ≤ (Fintype.card (Signs ι) : ℝ)⁻¹ := by positivity
  have step (k : ℕ) : average (fun ω => pot ω (k+1)) ≤ average (fun ω => pot ω k) := by
    let e := flip {i | gate i=k}
    have past (ω : Signs ι) (t : ℕ) (ht : t ≤ k) : S (e ω) t = S ω t := by
      unfold S signedBefore
      apply sum_congr rfl; intro i _
      by_cases h : gate i<t
      · have hne : gate i ≠ k := by omega
        simp [h,e,flip,hne]
      · simp [h]
    have rm (ω : Signs ι) (t : ℕ) (ht : t ≤ k) : M (e ω) t = M ω t := by
      induction t with
      | zero => exact congrArg abs (past ω 0 (Nat.zero_le _))
      | succ t ih =>
        change max (M (e ω) t) |S (e ω) (t+1)| = _
        rw [ih (by omega),past ω _ ht]; rfl
    have refl (ω : Signs ι) : S ω (k+1)+S (e ω) (k+1)=2*S ω k := by
      unfold S signedBefore; rw [← sum_add_distrib,Finset.mul_sum]
      apply sum_congr rfl; intro i _
      rcases lt_trichotomy (gate i) k with h|h|h
      · simp [h,h.ne,h.trans (Nat.lt_succ_self _),e,flip,two_mul]
      · simp [h,e,flip,sign_neg]
      · simp [Nat.not_lt.mpr (Nat.succ_le_of_lt h),h.not_lt]
    have contract (ω : Signs ι) : 2*|S ω k| ≤ |S ω (k+1)|+|S (e ω) (k+1)| := by
      simpa only [refl,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using abs_add_le (S ω (k+1)) (S (e ω) (k+1))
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
    | zero => simp [pot,M,S,running,signedBefore,average]
    | succ k ih => exact (step k).trans ih
  let v (i : ι) := if gate i < n then w i else 0
  have last (ω : Signs ι) : S ω n = ∑ i,sign (ω i)*v i := by
    unfold S signedBefore; apply sum_congr rfl; intro i _; simp [v,mul_ite]
  have energy := sign_variance v
  rw [← funext (fun ω => congrArg (·^2) (last ω))] at energy
  have bound : ∑ i,(v i)^2 ≤ ∑ i,(w i)^2 := by
    apply sum_le_sum; intro i _; dsimp [v]; split_ifs <;> simp [sq_nonneg]
  have point (ω : Signs ι) : (M ω n)^2 ≤ 2*pot ω n+4*(S ω n)^2 := by
    dsimp [pot]; nlinarith only [sq_nonneg (M ω n-2*|S ω n|),sq_abs (S ω n)]
  have sum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := univ) (fun ω _ => point ω)) scale
  simp only [sum_add_distrib,← Finset.mul_sum] at sum
  have station := neg n
  unfold average at station energy ⊢
  change _ * (∑ ω,M ω n ^ 2) ≤ _
  nlinarith only [sum,station,energy,bound]

end GTAll.Path
