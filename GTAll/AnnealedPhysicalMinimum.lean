import GTAll.AnnealedLocalizationEvent
import GTAll.AnnealedAdmissibleBudget
import GTAll.PassageEvents

namespace GTAll.ERCenter
open GTAll.ERFixedMargin Filter Finset MeasureTheory GTAll.Marks GTAll.HitTimes GTAll.Rows Real
open Classical

/-- Quantitative localization for the actual mark queue. The strip radius R
is in service ranks. Neither the event nor its probability is evaluated
on a fresh collection of independent samples for different service ranks. -/
theorem original_early_minimum_price (c q₀ L x : ℝ) (cp : 0<c) (qp : 0<q₀) (large : 1+16*c/q₀<L) :
    ∀ᶠ d : ℝ in atTop,∀ n : ℕ,d^7≤n →
    ∀ (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ],
    ν.real {0}=0 → ν.real {1}=(1-c/d)/d → q₀≤ν.real {2} → μ.real {true}=d/n →
    let q := ν.real {2}
    let w := sqrt (n/(q*d^3))
    let M := cutoff L n d
    let g := thresholdCDF ν
    let k := firstGridMax (height n (d/n) g) M
    let C := height n (d/n) g k
    let D := 1+|x*w| *(2*L/d^2)
    ∀ S : Finset (Fin n),S.card=⌊C+x*w⌋₊ →
    ∀ R E : ℝ,2≤R → 0<E →
    let G := q₀*d^2/(64*n)*R^2
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)
    let F t (z : (Fin n → ℕ) × Innovations n (Fin n)) := (S.card:ℝ)+lastingCount S z.1 (fullTape S z.1 z.2) t-t
    P.real {z | ¬∃ j≤M,(∀ t≤M,F j z≤F t z) ∧ |F j z-(x*w+centeredCount S ν μ k z)|≤D+E}
      ≤16*(1+4*L)*M/G^2+128*(1+4*L)*R/E^2 := by
  filter_upwards [grid_geometry c q₀ L cp qp large,true_center_basin c q₀ L cp qp large,
    shifted_seed_budget_admissible c q₀ L x cp qp large,original_early_noise_price c q₀ L cp qp large,
    actual_early_strip_price c q₀ L cp qp large,eventually_ge_atTop (1:ℝ)] with d grid basin admiss global local' d1
  intro n n7 ν μ _ _ zero one two rate q w M g k C D S sc R E radius ep G P F
  have dp := zero_lt_one.trans_le d1
  have n5 := (pow_le_pow_right₀ d1 (by decide : 5≤7)).trans n7
  have law := (threshold_law_of_atoms ν zero one two).1
  have geom := grid n n5 g law
  have np := geom.pop
  have h := Nat.find_spec (exists_grid_maximizer (height n (d/n) g) M)
  change Maximizes (height n (d/n) g) M k at h
  let Q (t : ℕ) := bin (d/n) t g
  let m (t : ℕ) := C+(n-C)*Q t-t
  let shift (t : ℕ) := ((S.card:ℝ)-C)*(1-Q t)
  let Z := @centeredCount (Fin n) _ _ n S ν μ
  have curves := basin n n5 g law
  have mz : m k=0 := curves.1
  have pr (t : ℕ) : erParameter ν μ t=Q t := by
    dsimp only [Q]
    rw [←rate,←threshold_crossing_real]; exact congrArg ENNReal.toReal (threshold_binomial_parameter t ν μ).symm
  have id (t z) : F t z=m t+shift t+Z t z := by
    rw [show F t z=_ from count_split S ν μ t z]
    simp only [meanLine,Fintype.card_fin,pr,m,shift,Z]; ring
  let u := k-⌊R⌋₊
  let v := min M (k+⌊R⌋₊)-u
  have strip := clipped_rank_strip M k h.1 R (by linarith)
  have gp : 0<G := by
    have rp : 0<R := by linarith only [radius]
    dsimp only [G]
    positivity
  have Cpos := (admiss n n7 g law q two).1
  have shiftBd (t) (ht : t≤M) : |shift t-x*w|≤D := by
    have bound := grid_response_bound law geom t ht
    have lt : Q t<1 := no_marks _ (div_nonneg dp.le np.le) geom.rate t g law.zero (fun j => (law.support j).2)
    dsimp only [shift]
    rw [sc]
    exact (actual_mean_shift_error Cpos bound.1 lt.le).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left bound.2.1 (abs_nonneg _)) 1)
  have nn (t) (ht : t≤M) : 0≤m t := by
    rw [show m t=_ from GTAll.meanQueue_seed _ _ _ _ (no_marks _ (div_nonneg dp.le np.le) geom.rate t g law.zero (fun j => (law.support j).2)).ne]
    exact mul_nonneg (sub_nonneg.mpr (no_marks _ (div_nonneg dp.le np.le) geom.rate t g law.zero (fun j => (law.support j).2)).le)
      (sub_nonneg.mpr (h.2 _ ht))
  have out (t) (ht : t≤M) (outside : ¬(u≤t ∧ t≤u+v)) : 2*G≤m t := by
    have dist := strip.2.2.2.2 t ht outside
    let z := |(t:ℝ)-k|
    have low : R≤z := dist.le
    have half : R/2≤z-1 := by linarith only [low,radius]
    have price := mul_le_mul low half (by linarith only [radius]) (abs_nonneg _)
    have coef : 0≤q₀*d^2/(8*n) := by positivity
    apply le_trans _ (curves.2 t ht)
    calc
      2*G=(q₀*d^2/(8*n)/2)*(R*(R/2)) := by dsimp only [G]; ring
      _ ≤ (q₀*d^2/(8*n)/2)*(z*(z-1)) := mul_le_mul_of_nonneg_left price (div_nonneg coef (by norm_num))
      _ = _ := by dsimp only [z]; ring
  have inc := bad_minimum_in_noise_union M k u v h.1 m shift Z (x*w) D E G mz nn ep.le shiftBd out
  have globalP := global n n5 ν μ zero one two rate S G gp
  have localP := local' n n5 ν μ zero one two rate S u v k strip.1 strip.2.1 strip.2.2.1 E ep
  let Bad := {z | ¬∃ j≤M,(∀ t≤M,F j z≤F t z) ∧ |F j z-(x*w+Z k z)|≤D+E}
  have incl : Bad⊆{z | ∃ t≤M,G< |Z t z|}∪{z | ∃ t : ℕ,u≤t ∧ t≤u+v ∧ E< |Z t z-Z k z|} := by
    simpa only [Bad,id] using inc
  have sz := mul_le_mul_of_nonneg_left strip.2.2.2.1 (by
    have Lp : 0<L := by linarith only [large,div_pos (mul_pos (by norm_num : (0:ℝ)<16) cp) qp]
    positivity : 0≤64*(1+4*L))
  exact (measureReal_mono (μ:=P) incl).trans ((measureReal_union_le _ _).trans
    (add_le_add globalP (localP.trans (div_le_div_of_nonneg_right (sz.trans_eq (by ring)) (sq_nonneg _)))))

end GTAll.ERCenter
