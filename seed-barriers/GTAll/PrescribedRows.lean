import GTAll.Response
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace GTAll.Prescribed
open GTAll.Rows

theorem bin_mono_payoff {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ) {g h : ℕ → ℝ}
    (hgh : ∀ i, g i ≤ h i) : bin p k g ≤ bin p k h := by
  induction k generalizing g h with
  | zero => exact hgh 0
  | succ k ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih hgh) (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left (ih (fun j => hgh (j+1))) hp)

theorem bin_constant (p x : ℝ) (k : ℕ) : bin p k (fun _ => x)=x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bin,ih]; ring

theorem bin_range {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ) {g : ℕ → ℝ} {a b : ℝ}
    (ha : ∀ i, a ≤ g i) (hb : ∀ i, g i ≤ b) : bin p k g ∈ Set.Icc a b := by
  constructor
  · simpa only [bin_constant] using bin_mono_payoff hp hp' k ha
  · simpa only [bin_constant] using bin_mono_payoff hp hp' k hb

theorem bin_epochs (p : ℝ) (a b : ℕ) (g : ℕ → ℝ) :
    bin p (a+b) g = bin p a (fun i => bin p b (fun j => g (i+j))) := by
  induction a generalizing g with
  | zero => simp [bin]
  | succ a ih =>
    rw [Nat.succ_add,bin,ih,ih,bin]
    simp only [Nat.succ_add,Nat.add_succ]

theorem bin_smooth (k : ℕ) (g : ℕ → ℝ) (r : WithTop ℕ∞) :
    ContDiff ℝ r (fun p => bin p k g) := by
  induction k generalizing g with
  | zero => exact contDiff_const
  | succ k ih =>
    exact ((contDiff_const.sub contDiff_id).mul (ih g)).add
      (contDiff_id.mul (ih (fun j => g (j+1))))

theorem abs_delta {g : ℕ → ℝ} {c : ℝ} (h : ∀ j, |g j| ≤ c) (i j : ℕ) :
    |(delta^[i] g) j| ≤ 2^i*c := by
  induction i generalizing j with
  | zero => simpa using h j
  | succ i ih =>
    rw [Function.iterate_succ_apply',delta]
    apply (abs_sub _ _).trans
    rw [pow_succ]; linarith only [ih (j+1),ih j]

/-- A one-hit probability lower bound that is valid simultaneously for small
    and large binomial means. -/
theorem one_hit_lower {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (a : ℕ) :
    ((a:ℝ)*p)/(1+a*p) ≤ 1-(1-p)^a := by
  have one : 0 < 1+(a:ℝ)*p := by positivity
  apply (div_le_iff₀ one).mpr
  have h (n : ℕ) : (1-p)^n*(1+(n:ℝ)*p) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      have tmp := mul_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)*p^2) (pow_nonneg (sub_nonneg.mpr hp') n)
      nlinarith only [ih,tmp]
  linarith only [h a]

theorem hit_probability (p : ℝ) (a : ℕ) :
    bin p a (fun j => if 0 < j then 1 else 0) = 1-(1-p)^a := by
  induction a with
  | zero => simp [bin]
  | succ a ih =>
    rw [bin,ih]; simp only [Nat.zero_lt_succ,if_true,bin_constant,pow_succ]; ring

/-- Two independent groups of trials produce two distinct hits when each
    group has at least one hit. Extra trials and higher thresholds are allowed. -/
theorem two_hit_lower {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q)
    {k a : ℕ} (ha : 2*a ≤ k) {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j) (h2 : ∀ j ≥ 2, q ≤ g j) :
    q*(((a:ℝ)*p)/(1+a*p))^2 ≤ bin p k g := by
  let hit : ℕ → ℝ := fun j => if 0<j then 1 else 0
  let s := 1-(1-p)^a
  have hs : bin p a hit=s := hit_probability _ _
  have t0 : 0 ≤ (a:ℝ)*p/(1+a*p) := by positivity
  have st := one_hit_lower hp hp' a
  have sq := pow_le_pow_left₀ t0 st 2
  apply (mul_le_mul_of_nonneg_left sq hq).trans
  change q*s^2 ≤ _
  let k' := k-(a+a)
  rw [show k=a+(a+k') by dsimp [k']; omega,bin_epochs]
  have low (i : ℕ) : q*s*hit i ≤ bin p (a+k') (fun j => g (i+j)) := by
    rw [bin_epochs]
    have bnd (j : ℕ) : q*hit i*hit j ≤ bin p k' (fun n => g (i+(j+n))) := by
      have low' (n : ℕ) : q*hit i*hit j ≤ g (i+(j+n)) := by
        dsimp [hit]; split_ifs with hi hj hj
        · simpa using h2 _ (by omega)
        all_goals simpa using hg (i+(j+n))
      simpa only [bin_constant] using bin_mono_payoff hp hp' k' low'
    have t := bin_mono_payoff hp hp' a bnd
    have eq := affine p (q*hit i) 0 a hit
    simp only [add_zero,hs] at eq
    calc
      q*s*hit i = bin p a (fun j => q*hit i*hit j) := by rw [eq]; ring
      _ ≤ _ := t
  have eq := affine p (q*s) 0 a hit
  simp only [add_zero,hs] at eq
  calc
    q*s^2 = bin p a (fun i => q*s*hit i) := by rw [eq]; ring
    _ ≤ _ := bin_mono_payoff hp hp' a low

end GTAll.Prescribed
