import GTAll.SimpleLowerRegime
import GTAll.TypedShortfall
import GTAll.PrescribedDegree
import GTAll.ERScale

namespace GTAll.Enumeration
open Finset Filter
open scoped Topology
set_option autoImplicit false

/-- If n dominates d squared, then every list with its actual mean and
    square-root envelope satisfies the physical exponential simplicity bound. -/
theorem initial_lower_uniform (C : ℝ) :
    ∀ᶠ d : ℝ in atTop,∀ (D : PairingInstance),D.total=D.vertices*d → d^2≤D.vertices →
    (∀ i,|(D.degree i:ℝ)-d|≤C*Real.sqrt d) → Real.exp (-96*d^2)≤D.simpleMass := by
  filter_upwards [GTAll.Endpoints.degree_band C,eventually_ge_atTop (1280:ℝ)] with d band large
  intro D exactMean pop envelope
  have dp : 0<d := by linarith
  have nn := (sq_pos_of_pos dp).trans_le pop
  have npos : 0<D.vertices := by exact_mod_cast nn
  let i : Fin D.vertices := ⟨0,npos⟩
  have lo := (band.2 (D.degree i) (envelope i)).1
  have positive : 1≤D.maximum := le_trans (by exact_mod_cast (show (1:ℝ)≤D.degree i by linarith)) (le_sup (mem_univ i))
  have cap : (D.maximum:ℝ)≤2*d := by
    have upper : D.maximum≤⌊2*d⌋₊ := Finset.sup_le (fun j _ => Nat.le_floor ((band.2 _ (envelope j)).2))
    exact (show (D.maximum:ℝ)≤(⌊2*d⌋₊:ℕ) by exact_mod_cast upper).trans (Nat.floor_le (by positivity))
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) cap 2
  have size : 320*(D.maximum:ℝ)^2≤D.total := by
    rw [exactMean]
    nlinarith only [sq,mul_le_mul_of_nonneg_right pop dp.le,mul_le_mul_of_nonneg_right large (sq_nonneg d)]
  unfold PairingInstance.total at size
  exact (Real.exp_le_exp.mpr (by nlinarith only [sq])).trans (direct_physical_lower D positive (by exact_mod_cast size))

/-- Covers both prescribed fixed-margin models, the cubic passage, and the
    Brownian/sequential regime: m=7 or m=4, with labelled n-vertex instances. -/
theorem initial_lower_sparse (C : ℝ) (m : ℕ) (hm : 2≤m) (d : ℕ → ℝ)
    (grow : Tendsto d atTop atTop) (sparse : Tendsto (fun n : ℕ => d n^m/(n:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,∀ (D : PairingInstance),D.vertices=n → D.total=n*d n →
      (∀ i,|(D.degree i:ℝ)-d n|≤C*Real.sqrt (d n)) → Real.exp (-96*d n^2)≤D.simpleMass := by
  filter_upwards [grow.eventually (initial_lower_uniform C),grow.eventually (eventually_ge_atTop (1:ℝ)),
    sparse.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop (1:ℕ)] with n reg dn ratio np
  intro D size total env
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  apply reg D (by simpa [size] using total) _ env
  rw [size]; exact (pow_le_pow_right₀ dn hm).trans ((div_lt_one pos).mp ratio).le

/-- Alternative size implication for the positive-deficit Gaussian branch,
    with no imposed power-law regime on d. -/
theorem gaussian_population {n d b K B k : ℝ} (d1 : 1≤d) (nn : 0≤n) (bp : 0<b)
    (kp : 0<k) (large : B^3≤k*d^3) (bcap : b≤B/d) (Klow : k*d^2≤K)
    (ignition : 1≤n*b^3/K) : d^2≤n := by
  have dp : 0<d := by linarith
  have pK := (mul_pos kp (sq_pos_of_pos dp)).trans_le Klow
  have cap := (le_div_iff₀ dp).mp bcap
  have h := pow_le_pow_left₀ (mul_nonneg bp.le dp.le) cap 3
  have signal := (one_le_div pK).mp ignition
  have upper := mul_le_mul_of_nonneg_left (h.trans large) nn
  rw [mul_pow] at upper
  have lower := mul_le_mul_of_nonneg_right (Klow.trans signal) (pow_nonneg dp.le 3)
  apply le_of_mul_le_mul_right (a:=k*d^3) _ (mul_pos kp (pow_pos dp 3))
  nlinarith only [lower,upper]

/-- Direct application to the Gaussian degree-list hypotheses: a diverging
    positive Lambda is eventually at least one. The variance deficit is
    permitted to approach zero. -/
theorem initial_lower_gaussian (c C q : ℝ) (hc : 0<c) (hq : 0<q) :
    ∀ᶠ d : ℝ in atTop,∀ (D : PairingInstance) [Nonempty (Fin D.vertices)] (g : ℕ → ℝ),
    D.total=D.vertices*d → GTAll.Prescribed.ListData c C q d D.degree g →
    let b := GTAll.Prescribed.b D.degree d g
    let K := GTAll.Prescribed.K D.degree d g
    0<b → 1≤D.vertices*b^3/K → Real.exp (-96*d^2)≤D.simpleMass := by
  let B := (|c|+1+C^2)+|c| *(C^2+1)
  let k := q/32
  have kp : 0<k := by dsimp [k]; positivity
  filter_upwards [initial_lower_uniform C,eventually_ge_atTop (16:ℝ),eventually_ge_atTop (4*C^2),
    GTAll.ERCenter.inverse_small 1 1 (by decide) _ (half_pos hq),
    GTAll.ERCenter.inverse_small (B^3) 3 (by decide) k kp] with d reg d16 enough mass scale
  intro D _ g mean data
  dsimp only; intro bp large
  have dp : 0<d := by linarith
  have root : C*Real.sqrt d≤d/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt dp.le]
    nlinarith only [mul_le_mul_of_nonneg_right enough dp.le]
  have q1 : (1-c/d)/d≤q/2 := (div_le_div_of_nonneg_right (sub_le_self _ (div_nonneg hc.le dp.le)) dp.le).trans
    (by simpa using mass.le)
  have bounds := GTAll.Prescribed.coefficient_bounds data hq d16 root q1
  apply reg D mean _ data.envelope
  apply gaussian_population (k:=k) (B:=B) (by linarith) (Nat.cast_nonneg D.vertices) bp kp
    ((div_le_iff₀ (pow_pos dp 3)).mp scale.le) ((le_abs_self _).trans bounds.2.2.1) _ large
  dsimp [k]; convert bounds.1 using 1; ring

end GTAll.Enumeration
