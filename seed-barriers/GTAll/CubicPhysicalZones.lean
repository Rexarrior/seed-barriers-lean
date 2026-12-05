import GTAll.CubicClockWindows
import GTAll.CubicLateClock

namespace GTAll.CubicPassage
open MeasureTheory GTAll.ClockMargins GTAll.Clocks
set_option autoImplicit false

theorem cubic_zones {L β ρ B C : ℝ} (L1 : 1≤L) (bp : 0<β) (b1 : β<1) (rp : 0<ρ) (Bp : 0≤B) (Cp : 0≤C) :
    ∃ A c : ℝ,0<A ∧ 0<c ∧ ∀ (n k : ℕ) [Nonempty (Fin n)] [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (deg : Fin n → ℕ) (ν : Fin n → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i))) (a : ℕ) (ha : a≤Fintype.card (Fin n))
    {d s u r : ℝ} (q : Zone),1≤d → (endCount k:ℝ)=n*d → (∀ i,(deg i:ℝ)≤2*d) →
    (∀ i,(ν i).real {1}≤C/d) → (∀ i,∀ᵐ j ∂ν i,0<j) → 0<a → (a:ℝ)≤B*n/d^3 →
    CubicTile q L β n d s u r → let e := cubicTileError q ρ n d s
    1≤e → (inputLaw deg ν a ha).real (deviation idx ν a u r e)≤A*(1+d^2)*Real.exp (-c*(n/d^4)) := by
  let U := 1/(1-β)
  let H := clockTime β
  let K := max L 2
  have up : 0≤U := div_nonneg zero_le_one (sub_pos.mpr b1).le
  have hp : 0≤H := (clock_inverse bp.le le_rfl b1).1
  have kp : 0<K := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_right _ _)
  obtain ⟨A,c,Ap,cp,first⟩ := cubic_physical_tile (H:=H) kp rp up Bp Cp
  obtain ⟨A',c',Ap',cp',last⟩ := late_clock rp hp
  refine ⟨max A A',min c c',lt_of_lt_of_le Ap (le_max_left _ _),lt_min cp cp',?_⟩
  intro n k _ _ _ _ deg ν _ idx a ha d s u r q d1 sum cap one pos ap seeds tile
  have dp : 0<d := by linarith
  have np : 0<(n:ℝ) := by exact_mod_cast (Fintype.card_fin n ▸ Fintype.card_pos (α:=Fin n))
  have r0 := tile.left.trans tile.ordered
  have hh := clock_time_hit r0
  have zβ : hitProb r≤β := by
    by_contra! inv
    have z := neg_lt_neg (Real.log_lt_log (sub_pos.mpr hh.1.2) (sub_lt_sub_left inv 1))
    change clockTime β<clockTime (hitProb r) at z
    rw [hh.2] at z
    exact (not_lt_of_ge tile.horizon) z
  have ru : r≤U*hitProb r := hh.2.ge.trans (by convert (clock_inverse hh.1.1 zβ b1).2.2 using 1; dsimp [U]; ring)
  have mag : 0≤(n:ℝ)/d^4 := by positivity
  have align {e : ℝ} (bound : (inputLaw deg ν a ha).real (deviation idx ν a u r e)≤A*(1+d^2)*Real.exp (-c*(n/d^4))) :
      (inputLaw deg ν a ha).real (deviation idx ν a u r e)≤(max A A')*(1+d^2)*Real.exp (-(min c c')*(n/d^4)) := by
    exact bound.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) mag)) (Real.exp_pos _).le (by positivity))
  cases q with
  | early =>
    dsimp [cubicTileError]; intro size; apply align
    have zr : hitProb r≤K*1/d^2 := tile.shape.2.trans (by simpa only [mul_one] using div_le_div_of_nonneg_right (le_max_left L 2) (sq_nonneg d))
    simpa only [one_pow,mul_one] using first n k deg ν idx a ha d1 sum (le_refl (1:ℝ)) tile.left tile.ordered tile.horizon zr ru cap one pos ap seeds (by simpa only [one_pow,mul_one] using size)
  | middle =>
    dsimp [cubicTileError]; intro size; apply align
    let x := d^2*s
    have bound := (div_le_iff₀ (pow_pos dp 2)).mp tile.shape.1
    have x1 : 1≤x := by dsimp [x]; nlinarith only [bound,L1]
    have sp : 0≤s := (div_nonneg (by linarith : 0≤L) (sq_nonneg d)).trans tile.shape.1
    have eq : K*x/d^2=K*s := by dsimp [x]; field_simp; ring
    have zr : hitProb r≤K*x/d^2 := by rw [eq]; exact tile.shape.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) sp)
    have norm : ρ*n*x^3/d^2=ρ*n*d^4*s^3 := by dsimp [x]; field_simp; ring
    rw [←norm] at size ⊢
    exact first n k deg ν idx a ha d1 sum x1 tile.left tile.ordered tile.horizon zr ru cap one pos ap seeds size
  | late =>
    dsimp [cubicTileError]; intro size
    have dn : (n:ℝ)/d^4≤n := div_le_self np.le (one_le_pow₀ d1)
    have a1 := mul_le_mul (le_max_right A A') (by nlinarith only [mul_nonneg dp.le (sub_nonneg.mpr d1)] : 1+d≤1+d^2) (by positivity : 0≤1+d) (Ap.trans_le (le_max_left _ _)).le
    have c1 := mul_le_mul (min_le_right c c') dn mag cp'.le
    apply (last n k deg ν idx a ha d1 sum tile.left tile.ordered tile.horizon cap pos ap size).trans
    exact mul_le_mul a1 (Real.exp_le_exp.mpr (by linarith only [c1])) (Real.exp_pos _).le (by positivity)
end GTAll.CubicPassage
