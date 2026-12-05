import GTAll.CubicPrescribedMean
import GTAll.CubicPhysicalPassage

namespace GTAll.CubicPassage
open GTAll.CubicFold GTAll.ClockMargins GTAll.ERFixedMargin GTAll.Clocks GTAll.Prescribed GTAll.ERCenter GTAll.TypedMargin Finset MeasureTheory
set_option autoImplicit false

/-- The signed margin tests on the physical drift at the exact two reference
    sizes, including every physical time within the late accessible horizon. -/
theorem prescribed_signs {n k : ℕ} [Nonempty (Fin n)] (deg : Fin n → ℕ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {c M d T B K L γ ε β m f s ρ : ℝ} (dp : 0<d) (cp : 0<c) (gp : 0<γ) (g1 : γ≤1)
    (b1 : β<1) (avg : mean (fun i => (deg i:ℝ))=d) (size : (endCount k:ℝ)=n*d)
    (start : T/d^2≤ε/d) (stop : ε/d≤β) (small : M/d≤γ*c/4)
    (center : Certificate c M T d B K L (GTAll.Prescribed.response deg d (thresholdCDF ν)) s)
    (fm : ∀ z∈Set.Icc (T/d^2) (ε/d),m*d^3*z^3≤GTAll.Prescribed.response deg d (thresholdCDF ν) z-z)
    (fl : ∀ z∈Set.Icc (ε/d) β,f≤GTAll.Prescribed.response deg d (thresholdCDF ν) z-z)
    (bounds : ∀ z∈Set.Ico 0 1,GTAll.Prescribed.response deg d (thresholdCDF ν) z<1)
    (rp : 0<ρ) (a : 8*ρ≤(1-β)*(γ*c/8)) (b : 8*ρ≤(1-β)*m) (g : 8*ρ≤(1-β)*f) :
    let A := A B K L/d^3
    let aLo := lowerReference (n*A) γ
    let aHi := upperReference (n*A) γ
    let t := clockTime s
    t∈Set.Icc 0 (clockTime (T/d^2)) ∧ hitProb t=s ∧
    testDrift (k:=k) deg (fun _ => ν) aLo t≤ -8*(ρ*n/d^2) ∧
    (∀ u,0≤u → hitProb u≤T/d^2 → 8*(ρ*n/d^2)≤testDrift (k:=k) deg (fun _ => ν) aHi u) ∧
    (∀ u y,0≤u → T/d^2≤hitProb u → hitProb u≤ε/d → 0≤y → y≤hitProb u →
      8*(ρ*n*d^4*y^3)≤testDrift (k:=k) deg (fun _ => ν) aHi u) ∧
    (∀ u,0≤u → ε/d≤hitProb u → hitProb u≤β → 8*(ρ*n*d)≤testDrift (k:=k) deg (fun _ => ν) aHi u) := by
  let F := GTAll.Prescribed.response deg d (thresholdCDF ν)
  let A := GTAll.CubicFold.A B K L/d^3
  let hi := upperReference (n*A) γ
  have np : 0<(n:ℝ) := by exact_mod_cast (Fintype.card_fin n ▸ Fintype.card_pos (α:=Fin n))
  have ss : s∈I T d := ⟨center.peak.interior.1.le,center.peak.interior.2.le⟩
  have sβ := ss.2.trans (start.trans stop)
  have x := clock_inverse ss.1 sβ b1
  have localSigns := reference_drifts center cp dp np gp g1 small
  have base (u : ℝ) (hu : 0≤u) : F (hitProb u)-hitProb u≤drift F ((hi:ℝ)/n) (hitProb u) := by
    unfold drift
    nlinarith only [mul_nonneg (div_nonneg (Nat.cast_nonneg (α:=ℝ) hi) np.le) (sub_nonneg.mpr (bounds _ (clock_time_hit hu).1).le)]
  have scale (z : ℝ) (h : z≤β) : n*d*(1-β)≤n*d*(1-z) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg np.le dp.le)
  have positive := sub_pos.mpr b1
  have mp : 0<m := pos_of_mul_pos_right (show 0<(1-β)*m by linarith only [rp,b]) positive.le
  have fp : 0<f := pos_of_mul_pos_right (show 0<(1-β)*f by linarith only [rp,g]) positive.le
  have p0 : 0<γ*c/(8*d^3) := by positivity
  have term := mul_le_mul_of_nonneg_right a (div_nonneg np.le (sq_nonneg d))
  have unit : (1-β)*(γ*c/8)*((n:ℝ)/d^2)=n*d*(1-β)*(γ*c/(8*d^3)) := by field_simp; ring
  rw [unit] at term
  dsimp only
  refine ⟨⟨x.1,clock_mono ss.2 ((start.trans stop).trans_lt b1)⟩,x.2.1,?_,?_,?_,?_⟩
  · rw [cubic_prescribed_drift deg ν dp avg size _ x.1,x.2.1]
    have h := mul_le_mul (scale s sβ) (show γ*c/(8*d^3)≤_ from (neg_neg _).symm.le.trans (neg_le_neg localSigns.1)) p0.le
      (mul_nonneg (mul_nonneg np.le dp.le) (sub_nonneg.mpr (sβ.trans b1.le)))
    nlinarith only [h,term,show 8*ρ*((n:ℝ)/d^2)=8*(ρ*n/d^2) by ring]
  · intro u hu early
    rw [cubic_prescribed_drift deg ν dp avg size _ hu]
    have s0 := (clock_time_hit hu).1
    have h := mul_le_mul (scale _ (early.trans (start.trans stop))) (localSigns.2 _ ⟨s0.1,early⟩) p0.le
      (mul_nonneg (mul_nonneg np.le dp.le) (sub_nonneg.mpr s0.2.le))
    convert term.trans h using 1; ring
  · intro u y hu uL uR yp yu
    rw [cubic_prescribed_drift deg ν dp avg size _ hu]
    have z := (clock_time_hit hu).1
    have mf := (fm _ ⟨uL,uR⟩).trans (base u hu)
    have power := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ yp yu 3) (mul_nonneg mp.le (pow_nonneg dp.le 3))
    have h := mul_le_mul (scale _ (uR.trans stop)) (power.trans mf) (by positivity) (mul_nonneg (mul_nonneg np.le dp.le) (sub_nonneg.mpr z.2.le))
    have unit := mul_le_mul_of_nonneg_right b (show 0≤n*d^4*y^3 by positivity)
    convert unit.trans (le_trans (le_of_eq (by ring)) h) using 1; ring
  · intro u hu uL uR
    rw [cubic_prescribed_drift deg ν dp avg size _ hu]
    have z := (clock_time_hit hu).1
    have h := mul_le_mul (scale _ uR) ((fl _ ⟨uL,uR⟩).trans (base u hu)) fp.le (mul_nonneg (mul_nonneg np.le dp.le) (sub_nonneg.mpr z.2.le))
    nlinarith only [h,mul_le_mul_of_nonneg_right g (mul_nonneg np.le dp.le)]
end GTAll.CubicPassage
