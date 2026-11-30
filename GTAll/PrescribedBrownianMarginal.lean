import GTAll.PrescribedBrownianUnits
import GTAll.PrescribedWindowCenteredOrdinary
import GTAll.PrescribedWindowOrdinaryGaussian

namespace GTAll.Prescribed
open MeasureTheory Finset Set Filter Topology Real GTAll.Clocks GTAll.GaussianLimit GTAll.ERCenter

private theorem small_clock_fraction {t : ℕ → ℝ} (tp : ∀ᶠ n in atTop,0<t n)
    (zero : Tendsto t atTop (𝓝 0)) : Tendsto (fun n => hitProb (t n)/t n) atTop (𝓝 1) := by
  have a := (tendsto_const_nhds (x:=(1:ℝ))).add zero
  rw [add_zero] at a
  have inv := a.inv₀ one_ne_zero
  rw [inv_one] at inv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' inv tendsto_const_nhds
  · filter_upwards [tp] with n h
    have u : 0<1+t n := by linarith
    have expo : 1+t n≤exp (t n) := by linarith only [add_one_le_exp (t n)]
    have invs := (one_div_le_one_div_of_le u expo)
    change (1+t n)⁻¹≤hitProb (t n)/t n
    apply (le_div_iff₀ h).mpr
    unfold hitProb
    rw [exp_neg]
    rw [one_div,one_div] at invs
    have eq : (1+t n)⁻¹*t n=1-(1+t n)⁻¹ := by field_simp [u.ne']
    linarith only [eq,invs]
  · filter_upwards [tp] with n h
    apply (div_le_iff₀ h).mpr
    dsimp [hitProb]
    linarith only [add_one_le_exp (-(t n))]

/-- Every fixed positive-time marginal of the *physical* leading field on
the Brownian clock has its Brownian law in the limit, for any sequence of
original seed identities of size O(a₀). This is a single-time statement. -/
theorem physical_brownian_clock_marginal (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βp : 0<β)
    (βq : β<q) (β1 : β<1) (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ) (S : ∀ n,Finset (Fin n))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (growth : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2}) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let a (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    ∀ X : ℝ,(∀ᶠ n in atTop,((S n).card:ℝ)≤X*a n) → ∀ s>0,∀ x : ℝ,
      Tendsto (fun n => (Measure.pi (fun i => clockRowLaw (j n i) (ν n))).real
        {w | -x≤ordinaryField (j n) (S n) (ν n) (s*u n) w/(d n*a n)})
        atTop (𝓝 (standardCDF (x/sqrt s))) := by
  intro A a u X cap s sp x
  obtain ⟨k,_,_,kp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq β1
  have band : ∀ᶠ n in atTop,k*(d n)^2≤A n ∧ A n≤4*(d n)^2 := by
    filter_upwards [dg.eventually model,degrees,atoms,eventually_gt_atTop (0:ℕ)] with n h e p np
    have m := h n np (j n) e.1 e.2.1 e.2.2 (ν n) p.1 p.2.1 p.2.2
    exact ⟨m.1,m.2.1⟩
  obtain ⟨ag,frac,uz,du⟩ := brownian_scales kp dg growth band
  let t n := s*u n
  let z n := hitProb (t n)
  have ss := sqrt_pos.mpr sp
  have pos : ∀ᶠ n : ℕ in atTop,0<d n ∧ 0<a n ∧ 0<t n ∧ sqrt (n*t n)=sqrt s*a n := by
    filter_upwards [band,dg.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n b dp nz
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    obtain ⟨ap,up,_,nu,_⟩ := brownian_units np ((mul_pos kp (sq_pos_of_pos dp)).trans_le b.1)
    change n*u n=a n^2 at nu
    refine ⟨dp,ap,mul_pos sp up,?_⟩
    dsimp only [t]
    rw [show (n:ℝ)*(s*u n)=s*(n*u n) by ring,nu,sqrt_mul sp.le,sqrt_sq ap.le]
  have ts : Tendsto t atTop (𝓝 0) := by simpa only [mul_zero] using uz.const_mul s
  have tp := pos.mono (fun _ h => h.2.2.1)
  have ranks := small_clock_fraction tp ts
  have exposure : Tendsto (fun n => d n*z n) atTop (𝓝 0) := by
    have lim := (du.const_mul s).mul ranks
    rw [mul_zero,zero_mul] at lim
    apply lim.congr'
    filter_upwards [tp] with n h
    change s*(d n*u n)*(z n/t n)=d n*z n
    rw [show s*(d n*u n)=d n*t n by dsimp [t]; ring]
    field_simp [h.ne']; ring
  have sparse : Tendsto (fun n : ℕ => ((S n).card:ℝ)/n) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun n => by positivity) _ (by simpa only [mul_zero] using frac.const_mul X)
    filter_upwards [cap] with n h
    change ((S n).card:ℝ)/n≤X*(a n/n)
    exact (div_le_div_of_nonneg_right h (Nat.cast_nonneg n)).trans_eq (by ring)
  have dom : ∀ᶠ n in atTop,0<t n ∧ 0≤z n ∧ z n<1 := tp.mono (fun n h => ⟨h,(GTAll.ClockMargins.clock_time_hit h.le).1⟩)
  have wide := ((tendsto_const_mul_atTop_of_pos ss).mpr ag).congr' (pos.mono fun _ h => h.2.2.2.symm)
  have ref := physical_ordinary_gaussian c C cp j d t z S ν dg wide
    (degrees.mono fun _ e => e.2.1) (degrees.mono fun _ e => e.2.2) (atoms.mono fun _ h => h.2.1)
    dom ranks exposure sparse (x/sqrt s)
  apply ref.congr'
  filter_upwards [pos] with n h
  let G := d n*a n
  let height := ordinaryRankHeight (j n) (S n) ((ν n).real {1}) (z n) (d n*sqrt (n*t n))
  have meas : Measurable height := by
    unfold height ordinaryRankHeight
    apply Finset.measurable_sum
    intro i _
    have m := (first_ordinary_hit_measurable (j n i) (GTAll.ClockMargins.clockTime (z n))).comp (show Measurable (fun w : ∀ v : Fin n,(Fin (j n v) → ℝ) × ℕ => w i) from measurable_pi_apply i)
    exact ((((measurable_of_countable (fun v : Bool => if v then (1:ℝ) else 0)).comp m).sub_const _).mul_const _).div_const _
  rw [map_measureReal_apply meas measurableSet_Ici]
  apply congrArg _
  ext w
  change -(x/sqrt s)≤height w ↔ _
  have inv := GTAll.ClockMargins.clock_time_hit h.2.2.1.le
  rw [show height w=_ from ordinary_height_eq_field (j n) (S n) (ν n) inv.1.1 inv.1.2 w,inv.2,h.2.2.2]
  change -(x/sqrt s)≤ordinaryField (j n) (S n) (ν n) (t n) w/(d n*(sqrt s*a n)) ↔
    -x≤ordinaryField (j n) (S n) (ν n) (t n) w/G
  rw [show ordinaryField (j n) (S n) (ν n) (t n) w/(d n*(sqrt s*a n))=
      (ordinaryField (j n) (S n) (ν n) (t n) w/G)/sqrt s by dsimp [G]; ring,←neg_div,div_le_div_iff_of_pos_right ss]

end GTAll.Prescribed
